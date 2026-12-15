-- Prove2me | Definitions.hex_d5.hex_b1.Def_NCEntropy30
-- name    : NCEntropy30
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T08:06:04.875772+00:00
-- url     : https://prove2.me/theorems/d5b136d7-8e94-51d0-b9ec-2cfd07075d76
-- title:
--   Local instruments for comparison without the matching
-- statement:
--   Retained payloads and classical reports can be read using a measurement chosen by the visible flag. Products of these measurements give the joint distribution on arbitrary input states across uses. The comparison operation processes only local records and public choices, leaving passive words intact. The matching used to analyze the entropy is absent from the channel input.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Theorem 1 and its Lean formalization. Lean modules include Noncomputability.PayloadTrace, Noncomputability.FirstReader, Noncomputability.SecondReader, Noncomputability.ParallelRead.

import Definitions.hex_08.hex_ea.Def_NCEntropy29

/- Noncomputability.PayloadTrace -/
section
/-! # Preservation of the original payload probabilities on each surviving port -/

namespace Noncomputability.Graph
open Sharing RandomPair RealPauli ReferencePurity Finset
open scoped Matrix Kronecker Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {b : ℕ} (L : Fin 5 → Change (V b)) (w : Fin 56 → Change (V b))
    (U : Mask.Dual (widths b) → unitary (Register (total b) 1))
    (act : Mask.ActsBySigns (widths b) (physical L w) U)
include act

private theorem payload_trace (H : AddSubgroup (Mask.Dual (widths b)))
    (keeps : ∀ φ ∈ H, ∀ v : Word b, φ (payload (v,0)) = 0)
    (X : Register (total b) 1) (y : Word b) :
    (noiseMap U H X * payloadProjector L w y).trace = (X * payloadProjector L w y).trace := by
  let P := payloadProjector L w y
  have fixed (g : H) : (U g.val).valᴴ * P * (U g.val).val = P := by
    have stable (v : Word b) :
        (U g.val).valᴴ * W (physical L w (payload (v,0))) * (U g.val).val =
          W (physical L w (payload (v,0))) := by
      rw [act g.val, keeps g.val g.property, sign_zero, one_smul]
    simp only [P, payloadProjector, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sum, Matrix.sum_mul, stable]
  have term (g : H) :
      ((U g.val).val * X * (U g.val).valᴴ * P).trace = (X * P).trace := by
    rw [Matrix.mul_assoc _ (U g.val).valᴴ, Matrix.mul_assoc, Matrix.trace_mul_comm,
      Matrix.mul_assoc, fixed]
  change (((Fintype.card H : ℂ)⁻¹ •
    (∑ g : H, (U g.val).val * X * (U g.val).valᴴ)) * P).trace = (X * P).trace
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.sum_mul, Matrix.trace_sum]
  simp only [term, sum_const, card_univ, nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (by exact_mod_cast Fintype.card_ne_zero) _

theorem retained_trace (S : Finset Site) (hs : .inr () ∈ S)
    (X : Register (total b) 1) (y : Word b) :
    (noiseMap U (Mask.forget (widths b) S) X * payloadProjector L w y).trace =
      (X * payloadProjector L w y).trace := by
  apply payload_trace L w U act
  intro φ hφ v
  apply hφ
  intro i hi
  rcases i with ((i|j)|⟨⟩)
  · exact ((mem_filter.mp hi).2 rfl).elim
  · exact ((mem_filter.mp hi).2 rfl).elim
  · exact hs

theorem switched_trace (R : Mask.Flag (widths b))
    (hs : ∃ t, ∀ i, Mask.retained (R i) = Graph.switch b t i)
    (X : Register (total b) 1) (y : Word b) :
    (noiseMap U (Mask.erase (widths b) R) X * payloadProjector L w y).trace =
      (X * payloadProjector L w y).trace := by
  obtain ⟨t,ht⟩ := hs
  apply payload_trace L w U act
  intro φ hφ v
  apply hφ
  rw [Mask.keep, decide_eq_true_eq]
  intro i
  rw [← Mask.mem_retained, ht]
  exact (switch_common _).mpr ⟨v,rfl⟩ t i

end Noncomputability.Graph
end

/- Noncomputability.FirstReader -/
section
/-! # Reading a retained payload or a classical report at a first port -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

open Graph Layout ReferencePurity RealPauli
open scoped Matrix Kronecker

private theorem quiet_classical {b : ℕ} {U : Signs b}
    {H : AddSubgroup (Mask.Dual (widths b))} {N : LocalMap b} (q : quiet U H N)
    (i j : Atom b) (z z' : PortData b) (ne : z ≠ z') :
    ReferencePurity.block (N.map (Matrix.single i j 1)) z z' = 0 := by
  rw [q]
  exact if_neg (fun h => ne (h.1.trans h.2.symm))

private theorem quiet_trace {b : ℕ} {U : Signs b}
    {H : AddSubgroup (Mask.Dual (widths b))} {N : LocalMap b} (q : quiet U H N)
    (X : QIT.CMatrix (Atom b)) :
    (noiseMap U H X).trace = X.trace := by
  have total : (N.map X).trace = ∑ z, (ReferencePurity.block (N.map X) z z).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, ReferencePurity.block]
  rw [N.tracePreserving] at total
  rw [sum_eq_single_of_mem 0 (mem_univ _)] at total
  · simpa [q X] using total.symm
  · intro z _ ne
    simp [q X, ne]

theorem first_reader {b n : ℕ} (C : Ports b) (U : Signs b)
    (act : Mask.ActsBySigns (widths b) (physical C.control C.helper) U)
    (Ψ : RawMap b)
    (report : ∀ h t, ReportsLabel (payloadProjector C.control C.helper)
      (readWord (some t) h) (Ψ h t))
    (χ : QIT.State (Atom b)) (S : Finset Site) (s : Seed b n)
    (keeps : s.1 = .inr () → .inr () ∈ S)
    (N : LocalMap b) (eq : firstOutput U Ψ χ S s N) :
    ∃ Γ : QIT.Channel (Atom b) (Word b),
      ReadsEffects (payloadProjector C.control C.helper) (firstSymbol s) N Γ := by
  let P := payloadProjector C.control C.helper
  have square (x : Word b) : (P x)ᴴ * P x = P x := by
    rw [show (P x)ᴴ = P x from payload_projector_adjoint _ _ _, payload_projector_mul, if_pos rfl]
  have project (X : QIT.CMatrix (Atom b)) (x : Word b) :
      (P x * X * (P x)ᴴ).trace = (X * P x).trace := by
    rw [Matrix.trace_mul_cycle, square, Matrix.trace_mul_comm]
  let blank : QIT.Channel (Atom b) (Word b) := QIT.Channel.replacer (QIT.Classical.basisState 0)
  have zero (X : QIT.CMatrix (Atom b)) (y : Word b) :
      blank.map X y y = if 0 = y then X.trace else 0 := by
    simp [blank, QIT.Channel.replacer_map, QIT.Classical.basisState_matrix,
      Matrix.single_apply, eq_comm]
  change ∃ Γ, ReadsEffects P (firstSymbol s) N Γ
  rcases s with ⟨((_ | t) | ⟨⟩),h,m,r⟩
  · change quiet U (Mask.forget (widths b) S) N at eq
    change ∃ Γ, ReadsEffects P (fun _ => (0,0)) N Γ
    refine ⟨blank, quiet_classical eq, ?_⟩
    intro i j z y
    rw [zero, eq]
    by_cases hz : 0 = z <;> by_cases hy : 0 = y
    · subst z
      subst y
      simp only [if_true, and_self, quiet_trace eq, ← Matrix.sum_apply]
      rw [show ∑ x, P x = 1 from payload_projector_sum _ _, ← Matrix.mul_one
        (Matrix.single i j (1:ℂ)), Matrix.trace_single_mul, one_smul]
    · simp [hy]
    · simp [hz, Ne.symm hz]
    · simp [hy]
  · have label (x : Word b) :
        firstSymbol (n := n) (.inl (some t),h,m,r) x = (readWord (some t) h x,0) := by
      cases t <;> rfl
    simp only [firstOutput] at eq
    have out : ReportsLabel P (readWord (some t) h) (Ψ h t) := report h t
    refine ⟨blank, ?_, ?_⟩
    · intro i j z z' ne
      rw [eq, out, if_neg ne, zero_smul]
    · intro i j z y
      rw [zero, eq, Matrix.trace_smul, χ.trace_eq_one, smul_eq_mul, mul_one, out, if_pos rfl]
      by_cases hy : 0 = y
      · simp [hy, label, project, Matrix.trace_single_mul]
      · simp [hy, label]
  · change quiet U (Mask.forget (widths b) S) N at eq
    have complete : ∑ x, (P x)ᴴ * P x = 1 := by
      simp only [square]
      exact payload_projector_sum _ _
    obtain ⟨Γ,out⟩ := report_exists P complete id
    change ∃ Γ, ReadsEffects P (fun x => (0,x)) N Γ
    refine ⟨Γ, quiet_classical eq, ?_⟩
    intro i j z y
    rw [eq]
    by_cases hz : 0 = z
    · subst z
      simp only [and_self, if_true, out _ y y, id, project, Prod.mk.injEq, true_and,
        Fintype.sum_ite_eq']
      rw [retained_trace _ _ _ act S (keeps rfl), Matrix.trace_single_mul, one_smul]
    · simp [hz, Ne.symm hz]

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.SecondReader -/
section
/-! # The second readout at silent and switched ports -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open Graph Layout ReferencePurity RealPauli
open scoped Classical Matrix Kronecker
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

private theorem idle_trace {b : ℕ} (N : LocalMap b) (X : QIT.CMatrix (Atom b))
    (idle : ∀ z : PortData b, z ≠ 0 → ReferencePurity.block (N.map X) z z = 0) (z : PortData b) :
    (ReferencePurity.block (N.map X) z z).trace = if z = 0 then X.trace else 0 := by
  by_cases hz : z = 0
  · subst z
    have split : (N.map X).trace = ∑ y, (ReferencePurity.block (N.map X) y y).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, ReferencePurity.block, Fintype.sum_prod_type]
    rw [if_pos rfl, ← N.tracePreserving X, split, sum_eq_single_of_mem 0 (mem_univ _)]
    intro y _ hy
    rw [idle y hy, Matrix.trace_zero]
  · rw [if_neg hz, idle z hz, Matrix.trace_zero]

private theorem corrected_effect {b : ℕ} (C : Ports b) (V : Signs b) (y : Word b) :
    (sectorOperator C.control C.helper V y)ᴴ * sectorOperator C.control C.helper V y =
      payloadProjector C.control C.helper y := by
  have unit : (V (flipCharacter y)).valᴴ * (V (flipCharacter y)).val = 1 :=
    (V (flipCharacter y)).property.1
  rw [sectorOperator, Matrix.conjTranspose_mul, payload_projector_adjoint, Matrix.mul_assoc,
    ← Matrix.mul_assoc _ (V (flipCharacter y)).val, unit, Matrix.one_mul,
    payload_projector_mul, if_pos rfl]

theorem second_reader {b n : ℕ} (C : Ports b) (V : Signs b)
    (act : Mask.ActsBySigns (widths b) (physical C.control C.helper) V)
    (Φ : QIT.Channel (Atom b) (Word b × Atom b))
    (store : StoresOutcome (sectorOperator C.control C.helper V) Φ)
    (R : Mask.Flag (widths b)) (t : Seed b n)
    (modes : t.1 = .inl none ∨ t.1 = .inl (some true))
    (switched : t.1 = .inl (some true) → ∃ l, ∀ i, Mask.retained (R i) = Graph.switch b l i)
    (N : LocalMap b) (eq : secondOutput V Φ R t N) :
    ∃ Δ : QIT.Channel (Atom b) Unit,
      ReadsEffects (payloadProjector C.control C.helper) (fun x => (letter t x,())) N Δ := by
  let Δ : QIT.Channel (Atom b) Unit := QIT.Channel.traceToUnit (Atom b)
  have discard (X : QIT.CMatrix (Atom b)) : Δ.map X () () = X.trace := by
    simpa [Matrix.trace] using Δ.tracePreserving X
  refine ⟨Δ, ?_⟩
  unfold secondOutput at eq
  rcases modes with ht | ht
  · rw [if_neg (by simp [ht])] at eq
    constructor
    · intro i j z w ne
      rw [eq, if_neg (fun h => ne (h.1.trans h.2.symm))]
    · rintro i j z ⟨⟩
      have idle (w : PortData b) (hw : w ≠ 0) :
          ReferencePurity.block (N.map (Matrix.single i j 1)) w w = 0 := by
        rw [eq, if_neg (fun h => hw h.1)]
      rw [discard, idle_trace N _ idle z]
      have mass : (Matrix.single i j (1 : ℂ)).trace =
          ∑ x, payloadProjector C.control C.helper x j i := by
        rw [← Matrix.sum_apply, payload_projector_sum]
        rw [← Matrix.mul_one (Matrix.single i j (1 : ℂ)), Matrix.trace_single_mul, one_smul]
      have quiet_letter (x : Word b) : letter t x = 0 := by
        simp [letter, seedMark, ht]
      rw [mass]
      by_cases hz : z = 0
      · subst z
        simp [quiet_letter]
      · simp [quiet_letter, hz, Ne.symm hz]
  · rw [if_pos ht] at eq
    constructor
    · intro i j z w ne
      rw [eq]
      split
      · next h => rw [store, if_neg (fun he => ne (Prod.ext he (h.1.trans h.2.symm)))]
      · rfl
    · rintro i j ⟨x,u⟩ ⟨⟩
      rw [discard, eq]
      by_cases hu : u = 0
      · subst u
        rw [if_pos ⟨rfl,rfl⟩, store, if_pos rfl, Matrix.mul_assoc, Matrix.trace_mul_comm,
          Matrix.mul_assoc, corrected_effect, switched_trace C.control C.helper V act R (switched ht),
          Matrix.trace_single_mul, one_smul]
        simp [letter, seedMark, ht]
      · rw [if_neg (fun h => hu h.1), Matrix.trace_zero]
        simp [letter, seedMark, ht, Ne.symm hu]

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.ParallelRead -/
section
/-! # Product effects for parallel readouts -/

namespace Noncomputability.Sampling
open scoped Kronecker

variable {A B C D Z Y W : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    [Fintype Z] [DecidableEq Z] [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]

open ReferencePurity Finset

private theorem reindex_entry (e : A ≃ B) (X : QIT.CMatrix A) (i j : B) :
    (QIT.Channel.reindex e).map X i j = X (e.symm i) (e.symm j) := by
  simp only [QIT.Channel.reindex, QIT.MatrixMap.ofReferenceIsometry_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply]
  simp [QIT.ReferenceIsometry.ofEquiv, ← Equiv.symm_apply_eq]

private theorem pair_block (Φ : QIT.Channel A (Z × B)) (Ψ : QIT.Channel C (Y × D))
    (a a' : A) (c c' : C) (z z' : Z) (y y' : Y) :
    block ((parallelRead Φ Ψ).map (Matrix.single (a,c) (a',c') 1)) (z,y) (z',y') =
      block (Φ.map (Matrix.single a a' 1)) z z' ⊗ₖ
        block (Ψ.map (Matrix.single c c' 1)) y y' := by
  rw [QIT.single_prod_eq_kronecker_single]
  ext u v : 1
  change (QIT.Channel.reindex (Equiv.prodProdProdComm Z B Y D)).map
    ((Φ.prod Ψ).map (Matrix.single a a' 1 ⊗ₖ Matrix.single c c' 1)) ((z,y),u) ((z',y'),v) = _
  rw [reindex_entry]
  erw [QIT.Channel.prod_map_kronecker Φ Ψ (Matrix.single a a' 1) (Matrix.single c c' 1)]
  rfl

private theorem aux_entry (Γ : QIT.Channel B W) (Δ : QIT.Channel D Unit)
    (X : QIT.CMatrix B) (T : QIT.CMatrix D) (w : W) :
    (parallelAux Γ Δ).map (X ⊗ₖ T) w w = Γ.map X w w * Δ.map T () () := by
  change (QIT.Channel.reindex (Equiv.prodUnique W Unit)).map ((Γ.prod Δ).map (X ⊗ₖ T)) w w = _
  rw [reindex_entry]
  erw [QIT.Channel.prod_map_kronecker Γ Δ X T]
  rfl

theorem parallel_reader {G H : Type} [Fintype G] [Fintype H]
    (P : G → QIT.CMatrix A) (Q : H → QIT.CMatrix C)
    (f : G → Z × W) (g : H → Y)
    (Φ : QIT.Channel A (Z × B)) (Ψ : QIT.Channel C (Y × D))
    (Γ : QIT.Channel B W) (Δ : QIT.Channel D Unit)
    (h : ReadsEffects P f Φ Γ) (k : ReadsEffects Q (fun x => (g x,())) Ψ Δ) :
    ReadsEffects (fun x : G × H => P x.1 ⊗ₖ Q x.2)
      (fun x => (((f x.1).1,g x.2),(f x.1).2)) (parallelRead Φ Ψ) (parallelAux Γ Δ) := by
  constructor
  · rintro ⟨a,c⟩ ⟨a',c'⟩ ⟨z,y⟩ ⟨z',y'⟩ ne
    rw [pair_block]
    by_cases hz : z = z'
    · have hy : y ≠ y' := fun he => ne (Prod.ext hz he)
      rw [k.classicalPart c c' y y' hy, Matrix.kronecker_zero]
    · rw [h.classicalPart a a' z z' hz, Matrix.zero_kronecker]
  · rintro ⟨a,c⟩ ⟨a',c'⟩ ⟨z,y⟩ w
    rw [pair_block, aux_entry, h.observed, k.observed, Fintype.sum_prod_type, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have combined : (((f i).1,g j),(f i).2) = ((z,y),w) ↔ g j = y ∧ f i = (z,w) := by
      simp [Prod.ext_iff, and_assoc, and_left_comm]
    simp only [combined, Matrix.kroneckerMap_apply, Prod.mk.injEq,
      and_true, ite_mul, mul_ite, zero_mul, mul_zero, ite_and]

end Noncomputability.Sampling
end

/- Noncomputability.ReadEffects -/
section
/-! # Product measurements on arbitrary joint states -/

namespace Noncomputability.Sampling
open Control ReferencePurity Finset
open scoped Classical Matrix Kronecker
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 3200000

variable {A B Z W G : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype Z] [DecidableEq Z] [Fintype W] [DecidableEq W] [Fintype G]

variable {n : ℕ} {X R T V H : Type} [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R]
    [Fintype T] [DecidableEq T] [Fintype V] [DecidableEq V] [Fintype H]

variable {P : G → QIT.CMatrix A} {f : G → Z × W}
    {Φ : QIT.Channel A (Z × B)} {Γ : QIT.Channel B W}

private theorem expand (Φ : QIT.Channel A (Z × B)) (X : QIT.CMatrix A) (z z' : Z) :
    block (Φ.map X) z z' = ∑ i, ∑ j, X i j • block (Φ.map (Matrix.single i j 1)) z z' := by
  rw [QIT.MatrixMap.map_eq_sum_single]
  ext u v : 1
  simp only [block, Matrix.sum_apply, Matrix.smul_apply]

theorem ReadsEffects.diagonal (a : ReadsEffects P f Φ Γ) (ρ : QIT.State A) :
    ∀ z z', z ≠ z' → block (Φ.applyState ρ).matrix z z' = 0 := by
  intro z z' h
  change block (Φ.map ρ.matrix) z z' = 0
  simp only [expand, a.classicalPart _ _ z z' h, smul_zero, sum_const_zero]

theorem ReadsEffects.law_of_state (a : ReadsEffects P f Φ Γ) (ρ : QIT.State A) :
    observationLaw Γ (Φ.applyState ρ) = law (fun x => (ρ.matrix * P x).trace.re) f := by
  funext ⟨z,w⟩
  have entry : observationLaw Γ (Φ.applyState ρ) (z,w) =
      (Γ.map (block (Φ.map ρ.matrix) z z) w w).re :=
    congrArg Complex.re (QIT.MatrixMap.kron_idChannel_left_apply_slice Γ.map
      (Φ.map ρ.matrix) (z,w) (z,w))
  rw [entry, expand]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    a.observed, mul_sum, Complex.re_sum]
  rw [show (∑ i, ∑ j, ∑ x, (ρ.matrix i j * (if f x = (z,w) then P x j i else 0)).re) =
    ∑ x, ∑ i, ∑ j, (ρ.matrix i j * (if f x = (z,w) then P x j i else 0)).re from by
      conv_lhs => arg 2; ext i; rw [sum_comm]
      rw [sum_comm]]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : f x = (z,w) <;>
    simp [hx, Matrix.trace, Matrix.mul_apply, Complex.re_sum]

/-- A tensor of linear maps acts coordinatewise on a product matrix.
The matrix need not be a state. -/
theorem Along.evaluate {d : R ≃ (Fin n → B)} {s : V ≃ (Fin n → W)}
    {L : Fin n → QIT.Channel B W} {D : QIT.Channel R V} (a : Along d s L D)
    (T₀ : QIT.CMatrix R) (T₁ : Fin n → QIT.CMatrix B)
    (entries : ∀ i j, T₀ i j = ∏ l, T₁ l (d i l) (d j l)) (u v : V) :
    D.map T₀ u v = ∏ l, (L l).map (T₁ l) (s u l) (s v l) := by
  unfold Along at a
  rw [QIT.MatrixMap.map_eq_sum_single]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, entries, a,
    ← prod_mul_distrib]
  let term (i : Fin n) (x y : B) :=
    T₁ i x y * (L i).map (Matrix.single x y 1) (s u i) (s v i)
  have row (x : R) :
      (∑ y, ∏ i, term i (d x i) (d y i)) = ∏ i, ∑ y, term i (d x i) y := by
    rw [Fintype.prod_sum]
    exact d.sum_comp (fun y => ∏ i, term i (d x i) (y i))
  calc
    _ = ∑ x, ∏ i, ∑ y, term i (d x i) y := sum_congr rfl fun x _ => row x
    _ = ∏ i, ∑ x, ∑ y, term i x y := by
      rw [Fintype.prod_sum]
      exact d.sum_comp (fun x => ∏ i, ∑ y, term i (x i) y)
    _ = _ := by
      refine prod_congr rfl fun i _ => ?_
      rw [QIT.MatrixMap.map_eq_sum_single]
      simp only [term, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

theorem reads_tensor
    (e : X ≃ (Fin n → A)) (d : T ≃ (Fin n → Z)) (r : R ≃ (Fin n → B))
    (s : V ≃ (Fin n → W)) (g : H ≃ (Fin n → G))
    (M : H → QIT.CMatrix X) (P₀ : Fin n → G → QIT.CMatrix A)
    (h : H → T × V) (f₀ : Fin n → G → Z × W)
    (factor : ∀ a i j, M a i j = ∏ l, P₀ l (g a l) (e i l) (e j l))
    (lookup : ∀ a, pairRows d s (h a) = fun i => f₀ i (g a i))
    (Λ : Fin n → QIT.Channel A (Z × B)) (Δ : Fin n → QIT.Channel B W)
    (read : ∀ i, ReadsEffects (P₀ i) (f₀ i) (Λ i) (Δ i))
    (Ψ : QIT.Channel X (T × R)) (Ξ : QIT.Channel R V)
    (main : Along e (pairRows d r) Λ Ψ) (side : Along r s Δ Ξ) :
    ReadsEffects M h Ψ Ξ := by
  constructor
  · intro i j z z' ne
    have diff : ∃ l, d z l ≠ d z' l := by
      by_contra! h
      exact ne (d.injective (funext h))
    obtain ⟨l,diff⟩ := diff
    ext u v : 1
    rw [block, Matrix.zero_apply, main]
    apply prod_eq_zero (mem_univ l)
    exact congrFun (congrFun ((read l).classicalPart (e i l) (e j l) _ _ diff)
      (r u l)) (r v l)
  · intro i j z w
    let X := block (Ψ.map (Matrix.single i j 1)) z z
    let Y := fun l => block ((Λ l).map (Matrix.single (e i l) (e j l) 1)) (d z l) (d z l)
    have entry (u v : R) : X u v = ∏ l, Y l (r u l) (r v l) :=
      main i j (z,u) (z,v)
    rw [side.evaluate X Y entry]
    simp only [Y, fun l => (read l).observed]
    rw [Fintype.prod_sum]
    symm
    refine Eq.trans ?_ (g.sum_comp (fun y => ∏ l,
      if f₀ l (y l) = (d z l,s w l) then P₀ l (y l) (e j l) (e i l) else 0))
    refine sum_congr rfl fun x _ => ?_
    have match_all : (∀ l, f₀ l (g x l) = (d z l,s w l)) ↔ h x = (z,w) := by
      rw [← (pairRows d s).injective.eq_iff, lookup]
      exact funext_iff.symm
    simp only [Fintype.prod_ite_zero, match_all, factor]

theorem tensor_reader
    (e : X ≃ (Fin n → A)) (d : T ≃ (Fin n → Z)) (r : R ≃ (Fin n → B))
    (s : V ≃ (Fin n → W)) (g : H ≃ (Fin n → G))
    (M : H → QIT.CMatrix X) (P₀ : Fin n → G → QIT.CMatrix A)
    (h : H → T × V) (f₀ : Fin n → G → Z × W)
    (factor : ∀ a i j, M a i j = ∏ l, P₀ l (g a l) (e i l) (e j l))
    (lookup : ∀ a, pairRows d s (h a) = fun i => f₀ i (g a i))
    (Λ : Fin n → QIT.Channel A (Z × B)) (Δ : Fin n → QIT.Channel B W)
    (read : ∀ i, ReadsEffects (P₀ i) (f₀ i) (Λ i) (Δ i)) :
    ∃ (Ψ : QIT.Channel X (T × R)) (Ξ : QIT.Channel R V),
      Along e (pairRows d r) Λ Ψ ∧ Along r s Δ Ξ ∧ ReadsEffects M h Ψ Ξ := by
  obtain ⟨Ψ, main⟩ := tensor_along e (pairRows d r) Λ
  obtain ⟨Ξ, side⟩ := tensor_along r s Δ
  exact ⟨Ψ,Ξ,main,side,reads_tensor e d r s g M P₀ h f₀ factor lookup Λ Δ read Ψ Ξ main side⟩

end Noncomputability.Sampling
end

/- Noncomputability.ControlRead -/
section
/-! # Reading a register according to a classical control -/

namespace Noncomputability.Sampling

open Finset QIT.MatrixMap
open scoped Matrix

theorem control_read {F B W : Type} [Fintype F] [DecidableEq F] [Fintype B] [DecidableEq B]
    [Fintype W] [DecidableEq W] (Γ : F → QIT.Channel B W) :
    ∃ Δ : QIT.Channel (F × B) W, ∀ X : QIT.CMatrix (F × B),
      Δ.map X = ∑ i, (Γ i).map (ReferencePurity.block X i i) := by
  choose K hK using fun i =>
    exists_kraus_of_choi_psd (Γ i).map (Γ i).completelyPositive
  let L (s : F × B × W) : Matrix W (F × B) ℂ := Matrix.of fun w x =>
    if s.1 = x.1 then K s.1 s.2 w x.2 else 0
  have action (X : QIT.CMatrix (F × B)) :
      ofKraus L X = ∑ i, (Γ i).map (ReferencePurity.block X i i) := by
    change (∑ s, L s * X * (L s)ᴴ) = _
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [hK]
    refine sum_congr rfl fun k _ => ?_
    ext w z
    rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_eq_single_of_mem i (mem_univ _)]
    · rw [Matrix.mul_apply]
      refine sum_congr rfl fun b _ => ?_
      rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_eq_single_of_mem i (mem_univ _)]
      · simp [Matrix.mul_apply, L, ReferencePurity.block]
      · intro j _ hj
        simp [L, Ne.symm hj]
    · intro j _ hj
      simp [L, Ne.symm hj]
  have tp : IsTracePreserving (ofKraus L) := by
    intro X
    rw [action, Matrix.trace_sum]
    simp_rw [fun i => (Γ i).tracePreserving (ReferencePurity.block X i i)]
    simp only [Matrix.trace, Matrix.diag_apply, ReferencePurity.block, Fintype.sum_prod_type]
  exact ⟨⟨ofKraus L, ofKraus_completelyPositive L, tp, ofKraus_mapsPositive L⟩, action⟩

end Noncomputability.Sampling
end

/- Noncomputability.BranchObservation -/
section
/-! # A flag selects the observation after a classical relabelling -/

namespace Noncomputability.Sampling
open Control ReferencePurity Finset
open scoped Matrix Kronecker Classical
set_option synthInstance.maxSize 8192
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

private theorem diagonal_entry {A B W : Type}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype W] [DecidableEq W]
    (Γ : QIT.Channel B W) (ρ : QIT.State (A × B)) (a : A) (w : W) :
    observationLaw Γ ρ (a,w) = (Γ.map (block ρ.matrix a a) w w).re :=
  congrArg Complex.re (QIT.MatrixMap.kron_idChannel_left_apply_slice Γ.map ρ.matrix (a,w) (a,w))

theorem branch_observation {F A B Z W : Type}
    [Fintype F] [DecidableEq F] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype Z] [DecidableEq Z] [Fintype W] [DecidableEq W]
    (E : QIT.Ensemble F (A × B)) (v : F × A → Z) (Γ : F → QIT.Channel B W) :
    ∃ Δ : QIT.Channel (F × B) W,
      observationLaw Δ (splitOutput v Prod.fst (flaggedOutput E)) =
        law (fun i : F × A × W => (E.probs i.1 : ℝ) * observationLaw (Γ i.1) (E.states i.1) i.2)
          (fun i => (v (i.1,i.2.1),i.2.2)) := by
  obtain ⟨Δ, ctrl⟩ := control_read Γ
  refine ⟨Δ, ?_⟩
  funext ⟨z,w⟩
  let h (i : F × A) := (v i, i.1)
  have expand : observationLaw Δ (splitOutput v Prod.fst (flaggedOutput E)) (z,w) =
      ∑ f, observationLaw (Γ f) (encodeRecord h (flaggedOutput E)) ((z,f),w) := by
    rw [diagonal_entry, ctrl, Matrix.sum_apply, Complex.re_sum]
    refine sum_congr rfl fun f _ => ?_
    rw [diagonal_entry]
    rfl
  rw [expand]
  simp only [observation_push, law, Fintype.sum_prod_type, h, Prod.mk.injEq, flagged_observation]
  refine sum_congr rfl fun f _ => ?_
  rw [sum_eq_single_of_mem f (mem_univ _)]
  · simp
  · intro g _ ne
    simp [ne]

end Noncomputability.Sampling
end

/- Noncomputability.BranchReports -/
section
/-! # Born probabilities for the entire block before deletion -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

open Graph Layout ReferencePurity
open scoped Matrix Kronecker

variable {m k b n : ℕ} {D : Type} [Fintype D] [DecidableEq D]

theorem branch_exists (C : Ports b) (s t : Seeds b n)
    (Λ : Fin n → QIT.Channel (Pair b) (Letters b × D))
    (localRead : ∀ i, PortReader C (s i) (t i) (Λ i)) :
    ∃ Ψ : Branch b n D, Along (atoms b n) (pairRows (letters b n) (Equiv.refl _)) Λ Ψ ∧
      FromPorts C s t Ψ := by
  obtain ⟨Ψ,h⟩ := tensor_along (atoms b n) (pairRows (letters b n) (Equiv.refl _)) Λ
  exact ⟨Ψ,h,Λ,h,localRead⟩

theorem branch_effects (C : Ports b) (s t : Seeds b n) (Ψ : Branch b n D)
    (localRead : FromPorts C s t Ψ) :
    ∃ Γ : QIT.Channel (Fin n → D) (Rows b n),
      ReadsEffects (jointEffect C) (reportOn s t) Ψ Γ := by
  obtain ⟨Λ,prod,localRead⟩ := localRead
  unfold PortReader at localRead
  choose Δ h using localRead
  obtain ⟨Γ,side⟩ := tensor_along (Equiv.refl _) (Equiv.refl _) Δ
  exact ⟨Γ,reads_tensor (atoms b n) (letters b n) (Equiv.refl _) (Equiv.refl _)
    (symbols b n) (jointEffect C) (fun _ => atomEffect C) (reportOn s t)
    (fun i => reportAt (s i) (t i)) (atom_factors C) (fun _ => rfl) Λ Δ h Ψ Γ prod side⟩

/-- The auxiliary channel is fixed before choosing the input.
Matrix units with different bra and ket indices are included. -/
theorem branch_law (C : Ports b) (s t : Seeds b n) (Ψ : Branch b n D)
    (localRead : FromPorts C s t Ψ) :
    ∃ Γ : QIT.Channel (Fin n → D) (Rows b n),
      ∀ (ρ : QIT.State (PortWord b n × PortWord b n))
        (E : QIT.Ensemble (Rows b n) (PortWord b n)), C.Reads ρ E →
        observationLaw Γ (Ψ.applyState ρ) = law (jointLaw C E) (reportOn s t) := by
  obtain ⟨Γ,eq⟩ := branch_effects C s t Ψ localRead
  refine ⟨Γ, ?_⟩
  intro ρ E read
  have proj : jointLaw C E = fun z => (ρ.matrix * jointEffect C z).trace.re :=
    funext fun z => C.joint_trace ρ E read z.1 z.2
  rw [proj]
  exact eq.law_of_state ρ

theorem flagged_entropy_eq {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (a : Ω → BellChoice b n) (c : Ω → Coins m k)
    (F₀ : QIT.Ensemble Ω (PortReports b n × (Fin n → D)))
    (diag : ∀ i z z', z ≠ z' → ReferencePurity.block (F₀.states i).matrix z z' = 0) :
    (flaggedReports a c F₀).vonNeumann = bits (fun i => (F₀.probs i : ℝ)) +
      ∑ i, (F₀.probs i : ℝ) * (F₀.states i).vonNeumann := by
  have inj : Function.Injective (fun i => (recordOf a c i,i.1)) := by
    intro i j e
    exact Prod.ext (congrArg Prod.snd e) (congrArg (fun z => z.1.2) e)
  unfold flaggedReports
  rw [split_entropy _ _ _ inj (flagged_diagonal F₀ diag), flagged_entropy]

private theorem with_flag {I G V : Type} [Fintype I] [DecidableEq I] [Fintype G]
    [DecidableEq V] (w : I → ℝ) (q : G → ℝ) (f : I → G → V) :
    (fun z : I × V => w z.1 * law q (f z.1) z.2) =
      law (fun z : G × I => q z.1 * w z.2) (fun z => (z.2,f z.2 z.1)) := by
  funext ⟨i,y⟩
  rw [law, law, mul_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single i]
  · simp [mul_ite, mul_comm]
  · intro j _ hj
    simp [hj]
  · simp

/-- Retaining the full flag permits the auxiliary channel to depend on
the branch, including on choices invisible in the compressed record. -/
theorem flagged_law {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    (C : Ports b) (ρ : QIT.State (PortWord b n × PortWord b n))
    (E : QIT.Ensemble (Rows b n) (PortWord b n)) (read : C.Reads ρ E)
    (a : Ω → BellChoice b n) (c : Ω → Coins m k)
    (F₀ : QIT.Ensemble Ω (PortReports b n × (Fin n → D)))
    (port : ∀ i, ∃ Ψ : Branch b n D,
      FromPorts C (tapeOf (a i) (c i)).1 (tapeOf (a i) (c i)).2.1 Ψ ∧
      F₀.states i = Ψ.applyState ρ) :
    (∀ z z', z ≠ z' → ReferencePurity.block (flaggedReports a c F₀).matrix z z' = 0) ∧
    (flaggedReports a c F₀).vonNeumann = bits (fun i => (F₀.probs i : ℝ)) +
      (∑ i, (F₀.probs i : ℝ) * (F₀.states i).vonNeumann) ∧
    ∃ Γ : QIT.Channel (Ω × (Fin n → D)) (Rows b n),
      observationLaw Γ (flaggedReports a c F₀) =
        law (fun z : Arrays b n × Ω => jointLaw C E z.1 * (F₀.probs z.2 : ℝ))
          (fun z => observeDraw (z.1,fine (a z.2) (c z.2))) := by
  choose Ψ build state using port
  have diag (i : Ω) : ∀ z z', z ≠ z' → ReferencePurity.block (F₀.states i).matrix z z' = 0 := by
    obtain ⟨_,h⟩ := branch_effects _ _ _ _ (build i)
    rw [state]
    exact h.diagonal ρ
  refine ⟨split_diagonal _ _ _, flagged_entropy_eq a c F₀ diag, ?_⟩
  choose Δ obs using fun i => branch_law _ _ _ _ (build i)
  obtain ⟨Γ,lawΓ⟩ := branch_observation F₀ (recordOf a c) Δ
  refine ⟨Γ, lawΓ.trans ?_⟩
  let out := fun i => reportOn (tapeOf (a i) (c i)).1 (tapeOf (a i) (c i)).2.1
  have side : (fun j : Ω × PortReports b n × Rows b n =>
        (F₀.probs j.1 : ℝ) * observationLaw (Δ j.1) (F₀.states j.1) j.2) =
      law (fun z : Arrays b n × Ω => jointLaw C E z.1 * (F₀.probs z.2 : ℝ))
        (fun z => (z.2,out z.2 z.1)) := by
    refine Eq.trans ?_ (with_flag (fun i => (F₀.probs i : ℝ)) (jointLaw C E) out)
    funext j
    rw [state, obs j.1 ρ E read]
  rw [side, law_then]
  exact congrArg (law _) (funext fun z => report_readout z.1 (tapeOf (a z.2) (c z.2)))

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.Gates -/
section
/-! # Actual port instruments and the joint auxiliary measurement -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

open Graph Layout ReferencePurity RealPauli
open scoped Matrix Kronecker

variable {b n m k : ℕ} {C : Ports b}

theorem gates_exist (C : Ports b) (even : 2 ∣ b) : Nonempty (Gates C) := by
  obtain ⟨U,hU⟩ := Mask.displacements (widths b) (physical C.control C.helper)
  obtain ⟨Φ,Ψ,χ,store,report,pure,_⟩ :=
    residual_family C.control C.helper U U hU hU even
  exact ⟨⟨U,U,hU,hU,Φ,Ψ,χ,store,report,pure⟩⟩

theorem at_port_exists (J : Gates C) (a : BellChoice b n) (c : Coins m k) (i : Fin n) :
    ∃ N, AtPort J a c i N := by
  obtain ⟨L, l⟩ := first_exists J.U J.Ψ J.χ (BellDraw.mask a.draw i) ((tapeOf a c).1 i)
  obtain ⟨R, r⟩ := second_exists J.V J.Φ (a.second i) ((tapeOf a c).2.1 i)
  exact ⟨parallelRead L R,L,R,l,r,rfl⟩

theorem at_port_reader (J : Gates C) (a : BellChoice b n) (c : Coins m k) (i : Fin n)
    (N : PairMap b) (build : AtPort J a c i N) :
    PortReader C ((tapeOf a c).1 i) ((tapeOf a c).2.1 i) N := by
  obtain ⟨L,R,l,r,rfl⟩ := build
  have keeps : ((tapeOf a c).1 i).1 = .inr () → .inr () ∈ BellDraw.mask a.draw i := by
    change modeX a.draw i = _ → _
    simp [modeX]
  have right : ((tapeOf a c).2.1 i).1 =
      .inl (if i ∈ switches a.draw then some true else none) := rfl
  have modes : ((tapeOf a c).2.1 i).1 = .inl none ∨ ((tapeOf a c).2.1 i).1 = .inl (some true) := by
    rw [right]
    split <;> simp
  have switch : ((tapeOf a c).2.1 i).1 = .inl (some true) →
      ∃ t, ∀ j, Mask.retained (a.second i j) = Graph.switch b t j := by
    rw [right]
    intro h
    apply a.switched
    by_contra hn
    simp [hn] at h
  obtain ⟨Γ,left⟩ := first_reader C J.U J.first J.Ψ J.report J.χ _ _ keeps L l
  obtain ⟨Δ,right⟩ := second_reader C J.V J.second J.Φ J.store _ _ modes switch R r
  exact ⟨parallelAux Γ Δ, parallel_reader _ _ _ _ L R Γ Δ left right⟩

theorem at_block_exists (J : Gates C) (a : BellChoice b n) (c : Coins m k) :
    ∃ N, AtBlock J a c N := by
  choose L h using at_port_exists J a c
  obtain ⟨N,prod,_⟩ := branch_exists C _ _ L (fun i => at_port_reader J a c i (L i) (h i))
  exact ⟨N,L,h,prod⟩

theorem at_block_reads (J : Gates C) (a : BellChoice b n) (c : Coins m k)
    (N : Branch b n (Pair b)) (build : AtBlock J a c N) :
    FromPorts C (tapeOf a c).1 (tapeOf a c).2.1 N := by
  obtain ⟨L,h,prod⟩ := build
  exact ⟨L,prod,fun i => at_port_reader J a c i (L i) (h i)⟩

/-- The channel is chosen before the joint state. No condition on the
state is used apart from the definition of the first measurement. -/
theorem at_block_law (J : Gates C) (a : BellChoice b n) (c : Coins m k)
    (N : Branch b n (Pair b)) (build : AtBlock J a c N) :
    ∃ Γ : QIT.Channel (Fin n → Pair b) (Rows b n),
      ∀ (ρ : QIT.State (PortWord b n × PortWord b n))
        (E : QIT.Ensemble (Rows b n) (PortWord b n)), C.Reads ρ E →
        observationLaw Γ (N.applyState ρ) =
          law (jointLaw C E) (reportOn (tapeOf a c).1 (tapeOf a c).2.1) :=
  branch_law C _ _ N (at_block_reads J a c N build)

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.FlaggedChannelModel -/
section
/-! # A family of channels chosen by a classical flag -/

noncomputable section
namespace Noncomputability.Sampling
open Finset
open scoped Matrix Kronecker Classical ComplexOrder
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

variable {Ω Z X Y : Type} [Fintype Ω] [DecidableEq Ω] [Fintype Z] [DecidableEq Z]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (E : QIT.Ensemble Ω Z) (N : Ω → QIT.Channel X Y)

def chosenOutputs (ρ : QIT.State X) : QIT.Ensemble Ω Y where
  probs := E.probs
  weights_sum := E.weights_sum
  states i := (N i).applyState ρ

end Noncomputability.Sampling
end
end

/- Noncomputability.FlaggedChannel -/
section
/-! # A channel with an explicit random flag and a branch-specific output -/

namespace Noncomputability.Sampling
open Finset
open scoped Matrix Kronecker Classical ComplexOrder
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

variable {Ω Z X Y : Type} [Fintype Ω] [DecidableEq Ω] [Fintype Z] [DecidableEq Z]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (E : QIT.Ensemble Ω Z) (N : Ω → QIT.Channel X Y)

theorem flagged_channel :
    ∃ Φ : QIT.Channel X (Ω × Y), ∀ ρ : QIT.State X,
      Φ.applyState ρ = (chosenOutputs E N ρ).cqState := by
  let T : QIT.MatrixMap X (Ω × Y) :=
    { toFun := fun A => ∑ i, E.probs i •
        ((Matrix.single i i (1 : ℂ)) ⊗ₖ (N i).map A)
      map_add' := by
        intro A B
        simp only [map_add, Matrix.kronecker_add, smul_add, sum_add_distrib]
      map_smul' := by
        intro c A
        simp only [map_smul, RingHom.id_apply, Matrix.kronecker_smul, smul_sum]
        exact sum_congr rfl fun i _ => smul_comm _ _ _ }
  have positive {D : Type} [Fintype D] [DecidableEq D] (A : Ω → QIT.CMatrix D)
      (ha : ∀ i, (A i).PosSemidef) :
      (∑ i, E.probs i • ((Matrix.single i i (1 : ℂ)) ⊗ₖ A i)).PosSemidef :=
    Matrix.posSemidef_sum univ fun i _ =>
      ((QIT.posSemidef_single i).kronecker (ha i)).smul (E.prob_nonneg i)
  have cp : QIT.MatrixMap.IsCompletelyPositive T := by
    let r (x : X × Ω × Y) := (x.2.1,x.1,x.2.2)
    have reorder : QIT.MatrixMap.choi T =
        (∑ i, E.probs i • ((Matrix.single i i (1 : ℂ)) ⊗ₖ
          QIT.MatrixMap.choi (N i).map)).submatrix r r := by
      ext x y : 1
      simp only [T, r, QIT.MatrixMap.choi, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply]
    unfold QIT.MatrixMap.IsCompletelyPositive
    rw [reorder]
    exact (positive _ (fun i => (N i).completelyPositive)).submatrix r
  have tp : QIT.MatrixMap.IsTracePreserving T := by
    intro A
    have tr (i : Ω) : ((N i).map A).trace = A.trace := (N i).tracePreserving A
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace_sum, Matrix.trace_smul,
      Matrix.trace_kronecker, QIT.trace_single_one, if_true, one_mul, tr,
      ← sum_smul, E.weights_sum, one_smul]
  exact ⟨⟨T, cp, tp, fun A h => positive (fun i => (N i).map A)
    (fun i => (N i).mapsPositive A h)⟩, fun _ => rfl⟩

end Noncomputability.Sampling
end

/- Noncomputability.SplitChannel -/
section
/-! # Splitting ordinary and flagged records by a fixed channel -/

namespace Noncomputability.Sampling

theorem split_channel {A B V K : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K] (v : A → V) (k : A → K) :
    ∃ N : QIT.Channel (A × B) (V × K × B), ∀ ρ, N.applyState ρ = splitOutput v k ρ := by
  let E := QIT.Channel.prepare fun a => QIT.Classical.basisState (v a, k a)
  refine ⟨(QIT.Channel.reindex (Equiv.prodAssoc V K B)).comp (E.prod (QIT.Channel.idChannel B)), ?_⟩
  intro ρ
  rw [QIT.Channel.applyState_comp, QIT.Channel.reindex_applyState]
  rfl

theorem flag_split_channel {F A B V K : Type} [Fintype F] [DecidableEq F]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K] (v : F × A → V) (k : F × A → K) :
    ∃ N : QIT.Channel (F × A × B) (V × K × B), ∀ E : QIT.Ensemble F (A × B),
      N.applyState E.cqState = splitOutput v k (flaggedOutput E) := by
  obtain ⟨N, hN⟩ := split_channel (B := B) v k
  refine ⟨N.comp (QIT.Channel.reindex (Equiv.prodAssoc F A B).symm), ?_⟩
  intro E
  rw [QIT.Channel.applyState_comp, QIT.Channel.reindex_applyState, hN]
  rfl

end Noncomputability.Sampling
end

/- Noncomputability.GatedReports -/
section
/-! # The provisional output channel and its local observation law -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

open Graph Layout ReferencePurity RealPauli
open scoped Matrix Kronecker

variable {b n m k : ℕ} {C : Ports b}

variable {Ω Z : Type} [Fintype Ω] [DecidableEq Ω] [Fintype Z] [DecidableEq Z]
variable {Δ : ℕ} {p F : ℝ}

theorem before_channel (E₀ : QIT.Ensemble Ω Z)
    (a : Ω → BellChoice b n) (c : Ω → Coins m k) (N : Ω → Branch b n (Pair b)) :
    ∃ Λ : QIT.Channel (PortWord b n × PortWord b n)
        (Record m k b n × Ω × (Fin n → Pair b)),
      ∀ ρ, Λ.applyState ρ = beforeDeletion E₀ a c N ρ := by
  obtain ⟨Λ,act⟩ := flagged_channel E₀ N
  obtain ⟨Δ,split⟩ := flag_split_channel (B := Fin n → Pair b) (recordOf a c) Prod.fst
  refine ⟨Δ.comp Λ, fun ρ => ?_⟩
  change Δ.applyState (Λ.applyState ρ) = _
  rw [act,split]
  rfl

theorem make_branches {Ω : Type} [Fintype Ω] [DecidableEq Ω] (J : Gates C) (a : Ω → BellChoice b n) (c : Ω → Coins m k) :
    ∃ N : Ω → Branch b n (Pair b), ∀ i, AtBlock J (a i) (c i) (N i) := by
  exact Classical.axiomOfChoice (fun i => at_block_exists J (a i) (c i))

theorem sampled_measurement (J : Gates C)
    (r : BellPlan m k Δ b p F) (h : OfferGraph r.n Δ) (g : OfferGraph k Δ)
    (uses : r.Uses h) (edges : r.H = g.H) (sites : r.V = g.S)
    (E₀ : QIT.Ensemble Ω Z) (a : Ω → BellChoice b r.n) (c : Ω → Coins m k)
    (N : Ω → Branch b r.n (Pair b)) (build : ∀ i, AtBlock J (a i) (c i) (N i))
    (tape : law (fun i => (E₀.probs i : ℝ)) (fun i => tapeOf (a i) (c i)) = tapeMass r h)
    (ρ : QIT.State (PortWord b r.n × PortWord b r.n))
    (E : QIT.Ensemble (Rows b r.n) (PortWord b r.n)) (read : C.Reads ρ E) :
    let σ := beforeDeletion E₀ a c N ρ
    (∀ i j, i ≠ j → ReferencePurity.block σ.matrix i j = 0) ∧
    σ.vonNeumann = bits (fun i => (E₀.probs i : ℝ)) +
      (∑ i, (E₀.probs i : ℝ) * ((N i).applyState ρ).vonNeumann) ∧
    ∃ Γ : QIT.Channel (Ω × (Fin r.n → Pair b)) (Rows b r.n),
      MeasuredLocally r g (jointLaw C E) σ Γ := by
  intro σ
  obtain ⟨diag,entropy,Γ,meas⟩ := flagged_law C ρ E read a c (portEnsemble E₀ N ρ)
    (fun i => ⟨N i, at_block_reads J (a i) (c i) (N i) (build i), rfl⟩)
  refine ⟨diag,entropy,Γ,?_⟩
  let q := jointLaw C E
  let w := fun i => (E₀.probs i : ℝ)
  let sample := fun z : Arrays b r.n × Tape m k b r.n => readout (pack z)
  let tapeFun := fun i => tapeOf (a i) (c i)
  let draws := fun x : PermutationTest.Site m → LocalTape b k => ∏ v, oneUse g p (x v)
  have same := tape.trans (one_use_flags r g h uses edges sites).1.symm
  have eq := congrArg (fun d => law d sample)
    ((pair_push q w id tapeFun).trans
      (show (fun z => law q id z.1 * law w tapeFun z.2) =
          law (fun z : Arrays b r.n × (PermutationTest.Site m → LocalTape b k) =>
            q z.1 * draws z.2) (fun z => (id z.1, numberTape r.e z.2)) by
        rw [pair_push q draws id (numberTape r.e)]
        exact funext fun z => congrArg (fun t => law q id z.1 * t) (congrFun same z.2)))
  simp only [law_then] at eq
  exact meas.trans eq

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.EarlyChoice -/
section
/-! # Restoring the fine law after drawing independent survival masks -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {m k Δ b n : ℕ} {p F : ℝ}

theorem early_restore (K : Keeps n) (v : Skeleton m k b n)
    (R : Fin n → Mask.Flag (Graph.widths b))
    (hs : ∀ j ∈ switches v.1.1, ∃ t, ∀ i, Mask.retained (R j i) = Graph.switch b t i) :
    fine (withKeeps K (earlyChoice v R hs)) v.2 = splitFull.symm (K,v) := by
  refine Prod.ext (Prod.ext rfl (Prod.ext (Prod.ext ?_ ?_) rfl)) rfl <;>
    funext i <;>
    simp [fine, withKeeps, earlyChoice, BellChoice.coarse, splitFull, restoreDecision] <;>
    apply Bool.eq_iff_iff.mpr <;> erw [decide_eq_true_eq]

theorem early_fine (r : BellPlan m k Δ b p F) (h : OfferGraph r.n Δ)
    (up : Switching.Law r.n (3/5)) (act sw : Switching.Law r.n p)
    (R : Skeleton m k b r.n → Fin r.n → Mask.Flag (Graph.widths b))
    (hs : ∀ v : Skeleton m k b r.n, ∀ j ∈ switches v.1.1, ∃ t, ∀ i,
      Mask.retained (R v j i) = Graph.switch b t i) :
    law (fun z : Keeps r.n × Skeleton m k b r.n =>
      keepMass p z.1 * preMass r h up act sw z.2)
      (fun z => fine (withKeeps z.1 (earlyChoice z.2 (R z.2) (hs z.2))) z.2.2) =
    fullMass r h up act sw := by
  rw [← split_full_law r h up act sw, law_then]
  simp_rw [early_restore, Prod.mk.eta, Equiv.symm_apply_apply]
  funext z
  simp [law]

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.GatedRun -/
section
/-! # Accounting for the survival coins in the provisional entropy -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

open Graph Layout ReferencePurity RealPauli
open scoped Matrix Kronecker

variable {b n m k : ℕ} {C : Ports b}

variable {Ω Z : Type} [Fintype Ω] [DecidableEq Ω] [Fintype Z] [DecidableEq Z]
variable {Δ : ℕ} {p F : ℝ}


private theorem drop_keeps {X Y : Type} [Fintype X] [DecidableEq Y]
    (w : X → ℝ) (f : X → Y) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    law (fun z : Keeps n × X => keepMass p z.1 * w z.2) (fun z => f z.2) = law w f := by
  funext y
  unfold law
  rw [Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : f i = y
  · simp only [if_pos h, ← sum_mul, (keep_valid n p hp).2, one_mul]
  · simp [h]

set_option linter.unusedSectionVars false in
theorem tape_before (r : BellPlan m k Δ b p F) (h : OfferGraph r.n Δ)
    (up : Switching.Law r.n (3/5)) (act sw : Switching.Law r.n p)
    (hu : ∀ S, up.mass S = ∏ j, if j ∈ S then (3:ℝ)/5 else 1-3/5)
    (ha : ∀ S, act.mass S = ∏ j, if j ∈ S then p else 1-p)
    (hs : ∀ S, sw.mass S = ∏ j, if j ∈ S then p else 1-p)
    (hp : p ∈ Set.Icc (0:ℝ) 1)
    (E₀ : QIT.Ensemble Ω Z) (a : Ω → BellChoice b r.n) (c : Ω → Coins m k)
    (post : law (fun z : Keeps r.n × Ω => keepMass p z.1 * (E₀.probs z.2 : ℝ))
      (fun z => fine (withKeeps z.1 (a z.2)) (c z.2)) = fullMass r h up act sw) :
    law (fun i => (E₀.probs i : ℝ)) (fun i => tapeOf (a i) (c i)) = tapeMass r h := by
  let w := fun i => (E₀.probs i : ℝ)
  let f := fun i => tapeOf (a i) (c i)
  have eq := (common_draw r h up act sw hu ha hs
    (fun z : Keeps r.n × Ω => keepMass p z.1 * w z.2)
    (fun z => withKeeps z.1 (a z.2)) (fun z => c z.2) post).2
  have proj := congrArg (fun d => law d Prod.snd) eq
  simp only [law_then] at proj
  refine (drop_keeps (n := r.n) w f hp).symm.trans (proj.trans ?_)
  refine (drop_keeps (n := r.n) (tapeMass r h) id hp).trans ?_
  funext t
  simp [law, eq_comm]

set_option linter.unusedSectionVars false in
theorem before_cost (E₀ : QIT.Ensemble Ω Z) (n : ℕ) (hp : p ∈ Set.Icc (0:ℝ) 1) :
    bits (fun z : Keeps n × Ω => keepMass p z.1 * (E₀.probs z.2 : ℝ)) =
      bits (keepMass p : Keeps n → ℝ) + bits (fun i => (E₀.probs i : ℝ)) := by
  refine product_bits _ (fun i => (E₀.probs i : ℝ)) (keep_valid n p hp).2 ?_
  simp only [← NNReal.coe_sum,E₀.weights_sum,NNReal.coe_one]

theorem run_of_gates {L : PermutationTest} (J : Gates C)
    (r : BellPlan m k Δ b p F) (g : OfferGraph k Δ) (h : OfferGraph r.n Δ)
    (uses : r.Uses h) (edges : r.H = g.H) (sites : r.V = g.S)
    (reps : Fin L.queries → Option (Fin k)) (hp : p ∈ Set.Ioc (0:ℝ) (1/10))
    (adm : (Δ:ℝ) * p^5 ≤ rawRate p / 2)
    (up : Switching.Law r.n (3/5)) (act sw : Switching.Law r.n p)
    (hu : ∀ S, up.mass S = ∏ j, if j ∈ S then (3:ℝ)/5 else 1-3/5)
    (ha : ∀ S, act.mass S = ∏ j, if j ∈ S then p else 1-p)
    (hs : ∀ S, sw.mass S = ∏ j, if j ∈ S then p else 1-p)
    (E₀ : QIT.Ensemble Ω Z) (a : Ω → BellChoice b r.n) (c : Ω → Coins m k)
    (post : law (fun z : Keeps r.n × Ω => keepMass p z.1 * (E₀.probs z.2 : ℝ))
      (fun z => fine (withKeeps z.1 (a z.2)) (c z.2)) = fullMass r h up act sw)
    (N : Ω → Branch b r.n (Pair b)) (build : ∀ i, AtBlock J (a i) (c i) (N i))
    (ρ : QIT.State (PortWord b r.n × PortWord b r.n))
    (E : QIT.Ensemble (Rows b r.n) (PortWord b r.n)) (read : C.Reads ρ E)
    {X u ξ S : ℝ}
    (value : bits (fun z : Keeps r.n × Ω => keepMass p z.1 * (E₀.probs z.2 : ℝ)) +
      BellPlan.preliminaryTotal p b r.n = (m+1:ℝ)*u)
    (start : BellPlan.preliminaryTotal p b r.n + X - 246*r.n ≤
      ∑ i, (E₀.probs i : ℝ) * ((N i).applyState ρ).vonNeumann)
    (replace : ∀ nn one, ReplacementBlock m ξ (b*p^31)
      (PublicReport.run r.e r.V r.G (compareState p nn one (beforeDeletion E₀ a c N ρ))).vonNeumann
      (∑ z, jointLaw C E z * Repair.rejection L reps (agrees r.e z)) S) :
    Nonempty (ReportRun L r reps (jointLaw C E) X u ξ S) := by
  have range : p ∈ Set.Icc (0:ℝ) 1 := ⟨hp.1.le,hp.2.trans (by norm_num)⟩
  have tape := tape_before r h up act sw hu ha hs range E₀ a c post
  obtain ⟨diag,eq,Γ,meas⟩ := sampled_measurement J r h g uses edges sites
    E₀ a c N build tape ρ E read
  refine run_of_local r g h uses edges sites reps hp adm meas diag ?_ replace
  rw [eq]
  rw [before_cost E₀ r.n range] at value
  have cost := (one_use_flags r g h uses edges sites).2
  linarith only [start,value,cost]

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.Extra -/
section
/-! # Normalization and entropy of the independent choices -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {b n : ℕ}

private theorem site_sum (b : ℕ) :
    ∑ z : Fin 3 × Mask.Flag (Graph.widths b), (1/3:ℝ) * Mask.weight (Graph.widths b) z.2 = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum, Mask.weight_sum, mul_one, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  norm_num

theorem extra_nonneg (u : Extra b n) : 0 ≤ extraMass u := by
  exact prod_nonneg fun i _ => mul_nonneg (by norm_num) (Mask.weight_nonneg _ _)

theorem extra_sum (b n : ℕ) : ∑ u : Extra b n, extraMass u = 1 := by
  let p := fun (_ : Fin n) (z : Fin 3 × Mask.Flag (Graph.widths b)) =>
    (1/3:ℝ) * Mask.weight (Graph.widths b) z.2
  change (∑ u : Extra b n, ∏ i, p i (u i)) = 1
  rw [← Fintype.prod_sum p]
  exact prod_eq_one fun _ _ => site_sum b

theorem extra_bits (b n : ℕ) :
    bits (extraMass : Extra b n → ℝ) = n *
      bits (fun z : Fin 3 × Mask.Flag (Graph.widths b) => (1/3:ℝ) * Mask.weight (Graph.widths b) z.2) := by
  let p := fun z : Fin 3 × Mask.Flag (Graph.widths b) => (1/3:ℝ) * Mask.weight (Graph.widths b) z.2
  exact (indexed_bits (fun _ : Fin n => p) (fun _ => site_sum b)).trans
    (by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul])

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.ChosenFine -/
section
/-! # Averaging over the independent masks before and after survival -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {m k Δ b n : ℕ} {p F : ℝ}

private theorem omit_extra {X Y U Z : Type} [Fintype X] [Fintype Y] [Fintype U] [DecidableEq Z]
    (s : X → ℝ) (q : Y → ℝ) (t : U → ℝ) (ht : ∑ u, t u = 1) (f : X × Y → Z) :
    law (fun z : X × Y × U => s z.1 * (q z.2.1 * t z.2.2)) (fun z => f (z.1,z.2.1)) =
      law (fun z : X × Y => s z.1 * q z.2) f := by
  funext w
  simp only [law, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases h : f (x,y) = w <;> simp [h, ← mul_sum, ht]

theorem chosen_fine (C : Layout.Ports b) (valid : C.Valid p)
    (r : BellPlan m k Δ b p F) (h : OfferGraph r.n Δ)
    (up : Switching.Law r.n (3/5)) (act sw : Switching.Law r.n p) :
    law (fun z : Keeps r.n × Initial m k b r.n =>
      keepMass p z.1 * initialMass r h up act sw z.2)
      (fun z => fine (withKeeps z.1 (chosen C valid z.2)) z.2.1.2) =
    fullMass r h up act sw := by
  simp only [chosen, early_restore, initialMass]
  rw [omit_extra (keepMass p) (preMass r h up act sw) extraMass (extra_sum b r.n) splitFull.symm,
    ← split_full_law r h up act sw, law_then]
  funext z
  simp [law]

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.InitialProbability -/
section
/-! # Initial draw and entropy of its public randomness -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {m k Δ b : ℕ} {p F : ℝ}

theorem initial_probability (r : BellPlan m k Δ b p F) (h : OfferGraph r.n Δ) (uses : r.Uses h)
    (up : Switching.Law r.n (3/5)) (act sw : Switching.Law r.n p)
    (hp : p ∈ Set.Ioc (0:ℝ) (1/10)) (adm : (Δ:ℝ) * p^5 ≤ rawRate p / 2) :
    (∀ z, 0 ≤ initialMass r h up act sw z) ∧ ∑ z, initialMass r h up act sw z = 1 := by
  obtain ⟨nn, total⟩ := pre_probability r h uses up act sw hp adm
  constructor
  · intro z
    exact mul_nonneg (nn z.1) (extra_nonneg z.2)
  · simp only [initialMass, Fintype.sum_prod_type, ← mul_sum, extra_sum, mul_one, total]

theorem initial_ensemble (r : BellPlan m k Δ b p F) (h : OfferGraph r.n Δ) (uses : r.Uses h)
    (up : Switching.Law r.n (3/5)) (act sw : Switching.Law r.n p)
    (hp : p ∈ Set.Ioc (0:ℝ) (1/10)) (adm : (Δ:ℝ) * p^5 ≤ rawRate p / 2) :
    ∃ E : QIT.Ensemble (Initial m k b r.n) Unit,
      ∀ z, (E.probs z : ℝ) = initialMass r h up act sw z := by
  obtain ⟨nn, total⟩ := initial_probability r h uses up act sw hp adm
  let E : QIT.Ensemble (Initial m k b r.n) Unit :=
    { probs := fun z => ⟨initialMass r h up act sw z, nn z⟩
      weights_sum := by
        apply NNReal.eq
        erw [NNReal.coe_sum, NNReal.coe_one]
        exact total
      states := fun _ => QIT.Classical.basisState () }
  exact ⟨E, fun _ => rfl⟩

theorem initial_bits (r : BellPlan m k Δ b p F) (h : OfferGraph r.n Δ) (uses : r.Uses h)
    (up : Switching.Law r.n (3/5)) (act sw : Switching.Law r.n p)
    (hp : p ∈ Set.Ioc (0:ℝ) (1/10)) (adm : (Δ:ℝ) * p^5 ≤ rawRate p / 2) :
    bits (fun z : Keeps r.n × Initial m k b r.n =>
      keepMass p z.1 * initialMass r h up act sw z.2) =
      bits (fullMass r h up act sw) + bits (extraMass : Extra b r.n → ℝ) := by
  have base := (pre_probability r h uses up act sw hp adm).2
  have kept := (keep_valid r.n p ⟨hp.1.le, hp.2.trans (by norm_num)⟩).2
  have joint := (initial_probability r h uses up act sw hp adm).2
  have split := injective_bits (fullMass r h up act sw) splitFull splitFull.injective
  rw [split_full_law, product_bits _ _ kept base] at split
  have init : bits (initialMass r h up act sw) =
      bits (preMass r h up act sw) + bits (extraMass : Extra b r.n → ℝ) :=
    product_bits _ _ base (extra_sum b r.n)
  rw [product_bits _ _ kept joint, init, ← add_assoc, split]

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.Provisional -/
section
/-! # One channel for the two input calculations -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

open Graph Layout ReferencePurity RealPauli
open scoped Matrix Kronecker

variable {b n m k : ℕ} {C : Ports b}

variable {Δ : ℕ} {p F : ℝ}

theorem provisional_exists
    (J : Gates C) (valid : C.Valid p)
    (r : BellPlan m k Δ b p F) (h : OfferGraph r.n Δ)
    (up : Switching.Law r.n (3/5)) (act sw : Switching.Law r.n p)
    (uses : r.Uses h) (hp : p ∈ Set.Ioc (0:ℝ) (1/10))
    (adm : (Δ:ℝ) * p^5 ≤ rawRate p / 2) :
    Nonempty (Provisional J valid r h up act sw) := by
  obtain ⟨E,weights⟩ := initial_ensemble r h uses up act sw hp adm
  obtain ⟨N,build⟩ := make_branches J
    (chosen C valid : Initial m k b r.n → _) initialCoins
  obtain ⟨Λ,out⟩ := before_channel E (chosen C valid) initialCoins N
  exact ⟨⟨E,weights,N,build,Λ,out⟩⟩

theorem provisional_fine
    (J : Gates C) (valid : C.Valid p)
    (r : BellPlan m k Δ b p F) (h : OfferGraph r.n Δ)
    (up : Switching.Law r.n (3/5)) (act sw : Switching.Law r.n p)
    (P : Provisional J valid r h up act sw) :
    law (fun z : Keeps r.n × Initial m k b r.n =>
      keepMass p z.1 * (P.flags.probs z.2 : ℝ))
      (fun z => fine (withKeeps z.1 (chosen C valid z.2)) (initialCoins z.2)) =
      fullMass r h up act sw := by
  simp only [P.weights]
  exact chosen_fine C valid r h up act sw

theorem provisional_bell
    (J : Gates C) (valid : C.Valid p)
    (r : BellPlan m k Δ b p F) (h : OfferGraph r.n Δ)
    (up : Switching.Law r.n (3/5)) (act sw : Switching.Law r.n p)
    (P : Provisional J valid r h up act sw) :
    law (fun z : Keeps r.n × Initial m k b r.n =>
      keepMass p z.1 * (P.flags.probs z.2 : ℝ))
      (fun z => ((withKeeps z.1 (chosen C valid z.2)).coarse, initialCoins z.2)) =
      fun z => experimentMass up act sw r.markRate (h.rate (p^5))
        (fun j i => h.rate (p^5) i j) z.1 * coinMass r.V r.γ z.2 := by
  have eq := full_projection r h up act sw
  rw [← provisional_fine J valid r h up act sw P, law_then] at eq
  exact eq

theorem provisional_cost
    (J : Gates C) (valid : C.Valid p)
    (r : BellPlan m k Δ b p F) (h : OfferGraph r.n Δ)
    (up : Switching.Law r.n (3/5)) (act sw : Switching.Law r.n p)
    (P : Provisional J valid r h up act sw)
    (uses : r.Uses h) (hp : p ∈ Set.Ioc (0:ℝ) (1/10))
    (adm : (Δ:ℝ) * p^5 ≤ rawRate p / 2) :
    bits (fun z : Keeps r.n × Initial m k b r.n =>
      keepMass p z.1 * (P.flags.probs z.2 : ℝ)) +
        BellPlan.preliminaryTotal p b r.n = (m+1:ℝ) * initialValue r h up act sw := by
  simp only [P.weights]
  rw [initial_bits r h uses up act sw hp adm, initialValue, mul_div_cancel₀ _ (by positivity)]

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.PassiveShift -/
section
/-! # Passive first words survive every comparison and check -/

namespace Noncomputability.Sampling.Pivot.PortRule
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {m k b n : ℕ}

theorem shiftInPerm_apply (u : Rows b n) (z : PortReports b n) :
    shiftInPerm u z = shiftIn u z := rfl

theorem shiftOutPerm_apply (u : Rows b n) (z : FinalRecord b n) :
    shiftOutPerm u z = shiftOut u z := rfl

theorem shiftIn_involutive (u : Rows b n) : Function.Involutive (shiftInPerm u) := by
  intro z
  change shiftIn u (shiftIn u z) = z
  refine Prod.ext ?_ rfl
  funext i
  simp [shiftIn, add_assoc, word_add_self]

theorem shiftOut_involutive (u : Rows b n) : Function.Involutive (shiftOutPerm u) := by
  intro z
  exact Prod.ext rfl (shiftIn_involutive u z.2)

/-- Translating unoffered full first words commutes with the comparison
record and leaves every live slot unchanged, even off the support. -/
theorem passive_shift (d : PortRule m k n) (u : Rows b n)
    (passive : ∀ i, u i ≠ 0 → d.w.1 i = .inl (some true)) (z : PortReports b n) :
    d.finish (shiftIn u z) = shiftOut u (d.finish z) ∧
      d.active (full (shiftIn u z)) = d.active (full z) := by
  have fixed (i j) (h : d.w.1 i = .inr j) : u i = 0 := by
    by_contra moved
    rw [passive i moved] at h
    contradiction
  have chk (i) (hi : i ∈ d.checked) : u i = 0 :=
    fixed i i (mem_filter.mp hi).2.1
  have src (e) (he : e ∈ d.edges) : u e.1 = 0 :=
    fixed e.1 e.2 (mem_filter.mp he).2.1
  constructor
  · refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · funext e
      by_cases he : e ∈ d.edges
      · simp [finish, shiftIn, shiftOut, diffs, full, he, src e he]
      · simp [finish, shiftOut, diffs, he]
    · funext i
      by_cases hi : u i = 0
      · simp only [finish, shiftIn, shiftOut, keep, hi, add_zero]
      · have nc : i ∉ d.checked := fun h => hi (chk i h)
        have ne : i ∉ d.edges.image Prod.fst := by
          intro h
          obtain ⟨e, he, rfl⟩ := mem_image.mp h
          exact hi (src e he)
        have alive : d.first i = some true := by
          simp [first, post, ne, nc, passive i hi, Noncomputability.Sampling.Nomination.width]
        simp [finish, shiftIn, shiftOut, keep, alive]
  · ext j
    by_cases h : d.e j.1 ∈ d.checked
    · rw [active, active, mem_filter, mem_filter]
      simp only [agrees, shiftIn, full, chk _ h, add_zero]
      rfl
    · simp [active, h]

end Noncomputability.Sampling.Pivot.PortRule
end

/- Noncomputability.SplitReport -/
section
/-! # Reversibility of the report split -/

namespace Noncomputability.Sampling.Pivot.PortRule
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {m k n b : ℕ} (d : PortRule m k n)

/-- The original report can be recovered even when both word slots
of the same port are nonzero. -/
theorem split_injective : Function.Injective (fun z : PortReports b n => (d.removed z, d.rest z)) := by
  let join (p : Arrays b n × PortReports b n) : PortReports b n :=
    (fun i => (if i ∈ d.erasedLeft then p.1.1 i else (p.2.1 i).1, (p.2.1 i).2),
     fun i => (if i ∈ d.erasedRight then p.1.2 i else (p.2.2 i).1, (p.2.2 i).2))
  refine Function.LeftInverse.injective (g := join) ?_
  intro z
  refine Prod.ext ?_ ?_
  · funext i
    by_cases hi : i ∈ d.erasedLeft <;> simp [join, removed, rest, retain, full, hi]
  · funext i
    by_cases hi : i ∈ d.erasedRight <;> simp [join, removed, rest, retain, full, hi]

private theorem keep_rest (a : Widths n) (I J : Masks n) (h : Fin n → Hash b)
    (x : Rows b n) (ok : ∀ i ∈ I ∪ J, a i = some true) :
    let z := message (draws a h) x
    (fun i => (if i ∈ I ∪ J then 0 else (z i).1, (z i).2)) =
      keep (post (post a J) I) z := by
  intro z
  have masks : post (post a J) I = post a (I ∪ J) := by
    funext i
    by_cases hi : i ∈ I <;> simp [post, hi]
  rw [masks]
  funext i
  by_cases hi : i ∈ I ∪ J
  · simp only [keep, post, if_pos hi, if_true]
    simp [z, message, draws, ok i hi]
  · simp only [keep, post, if_neg hi]
    by_cases absent : a i = none
    · simp [z, message, draws, absent]
    · rw [if_neg absent]

/-- On actual reports, the erased positions carry full words and
their half-word slots vanish. -/
theorem rest_on_reports (h : Tables b n) (x y : Rows b n) :
    let z := reports (width ∘ d.w.1) (width ∘ d.w.2) h x y
    d.rest z = (d.finish z).2 := by
  intro z
  refine Prod.ext ?_ ?_
  · apply keep_rest (width ∘ d.w.1) (d.edges.image Prod.fst) d.checked h.1 x
    intro i hi
    rcases mem_union.mp hi with edge | checked
    · obtain ⟨u, hu, rfl⟩ := mem_image.mp edge
      rw [Function.comp_apply, (mem_filter.mp hu).2.1]
      rfl
    · rw [Function.comp_apply, (mem_filter.mp checked).2.1]
      rfl
  · apply keep_rest (width ∘ d.w.2) (d.edges.image Prod.snd) d.checked h.2 y
    intro i hi
    rcases mem_union.mp hi with edge | checked
    · obtain ⟨u, hu, rfl⟩ := mem_image.mp edge
      rw [Function.comp_apply, (mem_filter.mp hu).2.2]
      rfl
    · rw [Function.comp_apply, (mem_filter.mp checked).2.2]
      rfl

end Noncomputability.Sampling.Pivot.PortRule
end

/- Noncomputability.SplitPassive -/
section
/-! # Translating passive words before or after the report split -/

namespace Noncomputability.Sampling.Pivot.PortRule
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {m k n b : ℕ} (d : PortRule m k n)

/-- The translation vanishes at every consumed first port.
It therefore acts only on the residual reports. -/
theorem split_passive (u : Rows b n)
    (passive : ∀ i, u i ≠ 0 → d.w.1 i = .inl (some true)) (z : PortReports b n) :
    d.removed (shiftIn u z) = d.removed z ∧
      d.rest (shiftIn u z) = shiftIn u (d.rest z) ∧
      (d.rest z = (d.finish z).2 ↔ d.rest (shiftIn u z) = (d.finish (shiftIn u z)).2) := by
  have fixed (i : Fin n) (hi : i ∈ d.erasedLeft) : u i = 0 := by
    have offered : ∃ j, d.w.1 i = .inr j := by
      rcases mem_union.mp hi with edge | checked
      · obtain ⟨v, hv, rfl⟩ := mem_image.mp edge
        exact ⟨v.2, (mem_filter.mp hv).2.1⟩
      · exact ⟨i, (mem_filter.mp checked).2.1⟩
    obtain ⟨j, h⟩ := offered
    by_contra moved
    rw [passive i moved] at h
    contradiction
  have moved : d.rest (shiftIn u z) = shiftIn u (d.rest z) := by
    refine Prod.ext ?_ rfl
    funext i
    by_cases hi : i ∈ d.erasedLeft
    · simp [rest, shiftIn, hi, fixed i hi]
    · simp [rest, shiftIn, hi]
  refine ⟨?_, moved, ?_⟩
  · refine Prod.ext ?_ rfl
    funext i
    by_cases hi : i ∈ d.erasedLeft
    · simp [removed, retain, full, shiftIn, hi, fixed i hi]
    · simp [removed, retain, hi]
  · rw [moved, (d.passive_shift u passive z).1]
    exact (shiftInPerm u).injective.eq_iff.symm

/-- A compatible report after a passive translation suffices to
identify the residual part of the original record. -/
theorem rest_from_reports (u : Rows b n)
    (passive : ∀ i, u i ≠ 0 → d.w.1 i = .inl (some true)) (z : PortReports b n)
    (h : Tables b n) (x y : Rows b n)
    (eq : shiftIn u z = reports (width ∘ d.w.1) (width ∘ d.w.2) h x y) :
    d.rest z = (d.finish z).2 := by
  apply (d.split_passive u passive z).2.2.mpr
  rw [eq]
  exact d.rest_on_reports h x y

end Noncomputability.Sampling.Pivot.PortRule
end

/- Noncomputability.PublicReport -/
section
/-! # The public split and the auxiliary payload measurement -/

namespace Noncomputability.Sampling.Pivot.PublicReport
open Control Survival Sharing Switching Nomination Finset PortRule
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {m k b n : ℕ} (e : Repair.Port m (Fin k) ≃ Fin n) (V : Masks k) (G : Edges n)
    (a : PublicReport m k b n) (z : Rows b n)

/-- The saved record gives the public choices needed to invert the split. -/
theorem saved_injective :
    Function.Injective (fun a : PublicReport m k b n => (erased e V G a, saved e V G a)) := by
  rintro ⟨w,h,c,r⟩ ⟨w',h',c',s⟩ eq
  simp only [saved, Prod.mk.injEq] at eq
  obtain ⟨er, _, ew, eh, ec, rs⟩ := eq
  subst w' h' c'
  let d : PortRule m k n := ⟨e,V,G,w,c⟩
  have same : r = s := d.split_injective (Prod.ext er rs)
  rw [same]

private theorem passive_fill (i : Fin n) (hi : fill a z i ≠ 0) :
    (rule e V G a).w.1 i = .inl (some true) := by
  by_contra h
  exact hi (if_neg h)

theorem complete_erased : erased e V G (complete a z) = erased e V G a :=
  ((rule e V G a).split_passive (fill a z) (passive_fill e V G a z) a.2.2.2).1

theorem complete_slots : slots e V G (complete a z) = slots e V G a :=
  ((rule e V G a).passive_shift (fill a z) (passive_fill e V G a z) a.2.2.2).2

/-- Completing the raw report or its saved part gives the same result.
The difference register is unaffected. -/
theorem complete_saved :
    saved e V G (complete a z) = ((saved e V G a).1, complete (saved e V G a).2 z) := by
  let d := rule e V G a
  have finish := (d.passive_shift (fill a z) (passive_fill e V G a z) a.2.2.2).1
  have rest := (d.split_passive (fill a z) (passive_fill e V G a z) a.2.2.2).2.1
  have diff := congrArg Prod.fst finish
  exact Prod.ext diff (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl rest)))

theorem complete_kept :
    saved e V G (complete a z) = kept e V G (complete a z) ↔ saved e V G a = kept e V G a := by
  have eq := ((rule e V G a).split_passive (fill a z) (passive_fill e V G a z) a.2.2.2).2.2
  simp only [saved, kept, Prod.mk.injEq, true_and]
  exact eq.symm

end Noncomputability.Sampling.Pivot.PublicReport
end

/- Noncomputability.PrepareRecords -/
section
/-! # Preparing fresh states and a public record from the observed labels -/

namespace Noncomputability.Sampling
open Finset
open scoped Kronecker

/-- Coherences between the observed labels do not affect the output.
The residual states need only be specified after grouping by each label. -/
theorem prepare_records {A F Z X B : Type} [Fintype A] [DecidableEq A] [Fintype F] [DecidableEq F]
    [Fintype Z] [DecidableEq Z] [Fintype X] [Fintype B] [DecidableEq B]
    (w : A → QIT.State F) (g : A → Z) (q : X → ℝ) (f : X → A) (D : X → QIT.State B)
    (ρ : QIT.State (A × B))
    (diag : ∀ i, ReferencePurity.block ρ.matrix i i =
      ∑ x, if f x = i then q x • (D x).matrix else 0) :
    ((((QIT.Channel.prepare (fun a => (w a).prod (QIT.Classical.basisState (g a)))).prod
      (QIT.Channel.idChannel B)).applyState ρ).reindex (Equiv.prodAssoc F Z B)).matrix =
      ∑ x, q x • ((w (f x)).prod ((QIT.Classical.basisState (g (f x))).prod (D x))).matrix := by
  rw [QIT.State.reindex_matrix, prepare_blocks]
  simp_rw [diag]
  ext ⟨i,z,u⟩ ⟨j,y,v⟩ : 1
  simp only [Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply, Matrix.sum_apply,
    Matrix.kroneckerMap_apply, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single_of_mem (f x) (mem_univ _)]
  · rw [if_pos rfl, Matrix.smul_apply, Matrix.smul_apply]
    let r := (w (f x)).matrix i j
    let s := (QIT.Classical.basisState (g (f x))).matrix z y
    change r * s * (q x • (D x).matrix u v) = q x • (r * (s * (D x).matrix u v))
    rw [mul_smul_comm, mul_assoc]
  · intro a _ ha
    rw [if_neg (Ne.symm ha), Matrix.zero_apply, mul_zero]

end Noncomputability.Sampling
end

/- Noncomputability.PortRule -/
section
/-! # Processing the observed ports without access to the matching -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

namespace PortRule

private theorem reads_full {b n : ℕ} (a : Widths n) (I : Masks n)
    (h : Fin n → Hash b) (x : Rows b n) (i : Fin n) (ok : post a I i = some true) :
    (message (draws a h) x i).1 = x i := by
  have eq : a i = some true := by
    by_cases hi : i ∈ I <;> simp [post, hi] at ok
    exact ok
  simp [message, draws, eq]

private theorem keep_post {b n : ℕ} (a : Widths n) (I J K : Masks n)
    (h : Fin n → Hash b) (x : Rows b n) :
    let w := post (post (post a I) J) K
    keep w (message (draws a h) x) = message (draws w h) x := by
  intro w
  funext i
  have ha : w i = none ∨ w i = a i := by
    by_cases hi : i ∈ I <;> by_cases hj : i ∈ J <;> by_cases hk : i ∈ K <;>
      simp [w,post,hi,hj,hk]
  rcases ha with absent | present
  · simp [keep, absent, message, draws]
    rfl
  · by_cases hi : a i = none <;> simp [keep, present, hi, message, draws]
    · rfl
    · exact ⟨rfl,rfl⟩

variable {m k n b : ℕ} (d : PortRule m k n)
    (a c : Widths n) (I J : Masks n)
    (left : width ∘ d.w.1 = post a I) (right : width ∘ d.w.2 = post c J)
include left right

/-- Only observed full symbols can contribute to a difference or
an equality test. All other surviving observations keep their own width. -/
theorem on_arrays (h : Tables b n) (x y : Rows b n) :
    d.finish (reports a c h x y) =
      (diffs d.edges x y, reports d.first d.second h x y) ∧
    d.active (full (reports a c h x y)) = d.active (x,y) := by
  have lx (i) (full : (width ∘ d.w.1) i = some true) :
      (message (draws a h.1) x i).1 = x i :=
    reads_full a I h.1 x i (by rw [← left]; exact full)
  have ry (i) (full : (width ∘ d.w.2) i = some true) :
      (message (draws c h.2) y i).1 = y i :=
    reads_full c J h.2 y i (by rw [← right]; exact full)
  constructor
  · refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext u
      by_cases hu : u ∈ d.edges
      · obtain ⟨_, L, R⟩ := mem_filter.mp hu
        have ex := lx u.1 (by rw [Function.comp_apply,L]; rfl)
        have ey := ry u.2 (by rw [Function.comp_apply,R]; rfl)
        simp only [finish, diffs, if_pos hu, full, reports, ex, ey]
      · simp [finish, diffs, hu]
    · change keep d.first (message (draws a h.1) x) = message (draws d.first h.1) x
      rw [first, left]
      exact keep_post a I _ _ h.1 x
    · change keep d.second (message (draws c h.2) y) = message (draws d.second h.2) y
      rw [second, right]
      exact keep_post c J _ _ h.2 y
  · ext j
    by_cases hit : d.e j.1 ∈ d.checked
    · obtain ⟨_, L, R⟩ := mem_filter.mp hit
      have ex := lx (d.e j.1) (by rw [Function.comp_apply,L]; rfl)
      have ey := ry (d.e j.1) (by rw [Function.comp_apply,R]; rfl)
      rw [active, active, mem_filter, mem_filter]
      simp only [agrees, full, reports, ex, ey]
    · simp [active, hit]

/-- Only the input diagonal on the report register matters. Each
diagonal block may carry an arbitrary quantum reference. -/
theorem run_arrays {X B : Type} [Fintype X] [Fintype B] [DecidableEq B]
    (q : X → ℝ) (h : Tables b n) (x y : X → Rows b n)
    (D : X → QIT.State B) (ρ : QIT.State (PortReports b n × B))
    (diag : ∀ i, ReferencePurity.block ρ.matrix i i =
      ∑ s, if reports a c h (x s) (y s) = i then q s • (D s).matrix else 0) :
    (d.run ρ).matrix = ∑ s, q s •
      ((freshWords (d.active (x s,y s)) b).prod
        ((QIT.Classical.basisState
          (diffs d.edges (x s) (y s), reports d.first d.second h (x s) (y s))).prod (D s))).matrix := by
  have hrun := prepare_records (fun z => freshWords (d.active (full z)) b)
    d.finish q (fun s => reports a c h (x s) (y s)) D ρ diag
  refine hrun.trans (sum_congr rfl fun s _ => ?_)
  obtain ⟨final,slots⟩ := d.on_arrays a c I J left right h (x s) (y s)
  simp only [final, slots]

end PortRule

end Noncomputability.Sampling.Pivot
end

/- Noncomputability.TestPortRule -/
section
/-! # The comparison channel on arbitrary arrays and a quantum reference -/

namespace Noncomputability.Sampling.Pivot.Test
open Control Survival Sharing Switching Nomination Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

variable {D : Type} {b n Δ m k : ℕ} {q : ℝ} (T : Test D b n Δ)
    (e : Repair.Port m (Fin k) ≃ Fin n) (V : Masks k) (G : Edges n) (w : Flags n)
    (c : Coins m k) (ord : T.ExactArrows G q)
    (checked : T.ExactChecks (representatives e V) q)
private theorem post_twice (a : Widths n) (I J : Masks n) :
    post (post a J) I = post a (I ∪ J) := by
  funext i
  by_cases hi : i ∈ I <;> simp [post, hi]

private theorem post_empty (a : Widths n) : a = post a ∅ := by
  funext i
  simp [post]

include ord checked

/-- The two kinds of execution together erase exactly the ports
that the comparison channel removes. -/
theorem port_rule (i : D) :
    let d : PortRule m k n := ⟨e,V,G,w,c⟩
    d.edges = T.arrows w ∧ d.first = T.left (i,w) ∧ d.second = T.right (i,w) ∧
      d.active (T.X i, T.Y i) = T.liveSlots e V (i,w) c := by
  intro d
  have edges : d.edges = T.arrows w := by
    ext x
    exact mem_filter.trans (ord.rule w x).symm
  have X : erasedX T.G (i,w) = (T.arrows w).image Prod.fst ∪ d.checked := by
    ext j
    simp [erasedX, checked.rule, Prod.exists, exists_or, PortRule.checked, d]
  have Y : erasedY T.G (i,w) = (T.arrows w).image Prod.snd ∪ d.checked := by
    ext j
    simp [erasedY, checked.rule, Prod.exists, exists_or, PortRule.checked, d]
  refine ⟨edges, ?_, ?_, rfl⟩
  · unfold PortRule.first left
    rw [post_twice, edges, X]
    rfl
  · unfold PortRule.second right
    rw [post_twice, edges, Y]
    rfl

/-- A single public table is used throughout this branch. -/
theorem port_run [Fintype D] {B : Type} [Fintype B] [DecidableEq B]
    (p : D → ℝ) (h : Tables b n) (R : D → QIT.State B)
    (ρ : QIT.State (PortReports b n × B))
    (diag : ∀ j, ReferencePurity.block ρ.matrix j j =
      ∑ i, if reports (firstW (i,w)) (secondW (i,w)) h (T.X i) (T.Y i) = j then
        p i • (R i).matrix else 0) :
    let d : PortRule m k n := ⟨e,V,G,w,c⟩
    (d.run ρ).matrix = ∑ i, p i •
      ((freshWords (T.liveSlots e V (i,w) c) b).prod
        ((QIT.Classical.basisState (T.W (i,w),
          reports (T.left (i,w)) (T.right (i,w)) h (T.X i) (T.Y i))).prod (R i))).matrix := by
  intro d
  have hrun := d.run_arrays (width ∘ w.1) (width ∘ w.2) ∅ ∅
    (post_empty _) (post_empty _) p h T.X T.Y R ρ diag
  refine hrun.trans (sum_congr rfl fun i _ => ?_)
  obtain ⟨edges, first, second, active⟩ := T.port_rule e V G w c ord checked i
  simp only [d, edges, first, second, active, W]

/-- The reporting tables may also vary with the hidden array index.
Only the diagonal of the report register enters the formula. -/
theorem port_run_tables [Fintype D] {B : Type} [Fintype B] [DecidableEq B]
    (p : D → ℝ) (h : D → Tables b n) (R : D → QIT.State B)
    (ρ : QIT.State (PortReports b n × B))
    (diag : ∀ j, ReferencePurity.block ρ.matrix j j =
      ∑ i, if reports (firstW (i,w)) (secondW (i,w)) (h i) (T.X i) (T.Y i) = j then
        p i • (R i).matrix else 0) :
    let d : PortRule m k n := ⟨e,V,G,w,c⟩
    (d.run ρ).matrix = ∑ i, p i •
      ((freshWords (T.liveSlots e V (i,w) c) b).prod
        ((QIT.Classical.basisState (T.W (i,w),
          reports (T.left (i,w)) (T.right (i,w)) (h i) (T.X i) (T.Y i))).prod (R i))).matrix := by
  intro d
  have hrun := prepare_records (fun z => freshWords (d.active (PortRule.full z)) b)
    d.finish p (fun i => reports (width ∘ w.1) (width ∘ w.2) (h i) (T.X i) (T.Y i)) R ρ diag
  refine hrun.trans (sum_congr rfl fun i _ => ?_)
  obtain ⟨final, slots⟩ := d.on_arrays (width ∘ w.1) (width ∘ w.2) ∅ ∅
    (post_empty _) (post_empty _) (h i) (T.X i) (T.Y i)
  obtain ⟨edges, first, second, active⟩ := T.port_rule e V G w c ord checked i
  simp only [final, slots]
  simp only [d, edges, first, second, active, W]

end Noncomputability.Sampling.Pivot.Test
end


