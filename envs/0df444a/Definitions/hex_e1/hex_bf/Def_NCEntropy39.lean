-- Prove2me | Definitions.hex_e1.hex_bf.Def_NCEntropy39
-- name    : NCEntropy39
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T08:23:41.053487+00:00
-- url     : https://prove2.me/theorems/e1bf4478-2b0b-560e-b5f3-20e39b759710
-- title:
--   A common Bell witness and computable flag entropies
-- statement:
--   For a prescribed matching, one Bell input gives both the comparison entropy estimate and the rejection probability of the measured uniform words. Finite descriptions enumerate the canonical relations, representatives and full-rank hashes. Integer powers and binary ceilings give arbitrary-precision approximations to the logarithms in the entropy of the random choices.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Theorem 1 and its Lean formalization. Lean modules include Noncomputability.BellPairEntry, Noncomputability.ProvisionalBellInput, Noncomputability.BellJointLaw, Noncomputability.ProvisionalBellLaw.

import Definitions.hex_30.hex_c5.Def_NCEntropy38
import Mathlib.Computability.Primrec.List
import Mathlib.Algebra.Module.ZMod

/- Noncomputability.BellPairEntry -/
section
/-! # Actual outputs on one matched pair of Bell registers -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset Graph Layout ReferencePurity RealPauli
open scoped Classical Matrix Kronecker
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 4800000

variable {m k b n : ℕ} {C : Ports b}

private theorem id_map {A : Type} [Fintype A] [DecidableEq A] (M : QIT.CMatrix A) :
    (QIT.Channel.idChannel A).map M = M := by
  simp [QIT.Channel.idChannel, QIT.MatrixMap.ofKraus]

private theorem idle_pair {A : Type} [Fintype A] [DecidableEq A] (ρ : QIT.State (A × A)) :
    ((QIT.Channel.idChannel A).prod (QIT.Channel.idChannel A)).applyState ρ = ρ := by
  apply QIT.State.ext
  ext x y : 1
  change QIT.MatrixMap.kron (QIT.Channel.idChannel A).map (QIT.Channel.idChannel A).map
    ρ.matrix x y = _
  erw [QIT.MatrixMap.kron_idChannel_left_apply_slice, id_map]

/-- The first input at i is paired with the second input at j. The actual
local channels act in their original order. The residual indices in the
entry formula list the second output first. -/
theorem bell_pair_entry (J : Gates C) (a : BellChoice b n) (c : Coins m k) (i j : Fin n)
    (L R : LocalMap b)
    (left : firstOutput J.U J.Ψ J.χ (BellDraw.mask a.draw i) ((tapeOf a c).1 i) L)
    (right : secondOutput J.V J.Φ (a.second j) ((tapeOf a c).2.1 j) R)
    (z v : PortData b) (x y : Pair b) :
    (L.prod R).map (Mask.bellState (Graph.total b) 1).matrix ((z,x.2),(v,x.1)) ((z,y.2),(v,y.1)) =
      rawPairEntry J.U J.V J.Φ (J.Ψ (a.table.1 i)) J.χ
        (BellDraw.mask a.draw i) (a.second j) (BellDraw.report a.draw i)
        (decide (j ∈ BellDraw.switches a.draw)) z v x y := by
  let S := BellDraw.mask a.draw i
  let K := Mask.erase (widths b) (a.second j)
  let I := QIT.Channel.idChannel (Atom b)
  let ρ := Mask.bellState (Graph.total b) 1
  obtain ⟨Q,hQ⟩ := noise_channel J.V K
  let Y := ((I.prod Q).applyState ρ).reindex (Equiv.prodComm _ _)
  have pair {D : Type} [Fintype D] [DecidableEq D]
      (P : QIT.Channel (Atom b) (Atom b)) (F : QIT.Channel (Atom b) D) (d e : D) (α : ℂ)
      (hL : ∀ X, L.map X (z,x.2) (z,y.2) = F.map (P.map X) d e * α) :
      let X := (I.prod P).applyState Y
      (L.prod R).map ρ.matrix ((z,x.2),(v,x.1)) ((z,y.2),(v,y.1)) =
        if j ∈ BellDraw.switches a.draw then
          if v.2 = 0 then ((J.Φ.prod F).applyState X).matrix
            ((v.1,x.1),d) ((v.1,y.1),e) * α else 0
        else
          if v = 0 then ((I.prod F).applyState X).matrix (x.1,d) (y.1,e) * α else 0 := by
    intro X
    have mode : ((tapeOf a c).2.1 j).1 = BellDraw.modeY a.draw j := rfl
    unfold secondOutput at right
    rw [mode] at right
    by_cases hs : j ∈ BellDraw.switches a.draw
    · rw [if_pos hs]
      rw [if_pos (by simp [BellDraw.modeY, BellDraw.secondWidth, initialSecond, hs])] at right
      have hR (M) : R.map M (v,x.1) (v,y.1) =
          J.Φ.map (Q.map M) (v.1,x.1) (v.1,y.1) * (if v.2 = 0 then 1 else 0) := by
        change ReferencePurity.block (R.map M) v v x.1 y.1 = _
        rw [right, hQ]
        by_cases hv : v.2 = 0 <;> simp [hv, ReferencePurity.block, K]
      have eq := swapped_pair L R P Q F J.Φ _ _ _ _ d e _ _ α _ hL hR ρ
      change _ = ((J.Φ.prod F).applyState X).matrix _ _ * _ at eq
      rw [eq]
      by_cases hv : v.2 = 0 <;> simp [hv]
    · rw [if_neg hs]
      rw [if_neg (by simp [BellDraw.modeY, BellDraw.secondWidth, initialSecond, hs])] at right
      have hR (M) : R.map M (v,x.1) (v,y.1) =
          I.map (Q.map M) x.1 y.1 * (if v = 0 then 1 else 0) := by
        change ReferencePurity.block (R.map M) v v x.1 y.1 = _
        rw [right, hQ]
        by_cases hv : v = 0 <;> simp [hv, K, I, id_map]
      have eq := swapped_pair L R P Q F I _ _ _ _ d e _ _ α _ hL hR ρ
      change _ = ((I.prod F).applyState X).matrix _ _ * _ at eq
      rw [eq]
      by_cases hv : v = 0 <;> simp [hv]
  have mode : ((tapeOf a c).1 i).1 = BellDraw.modeX a.draw i := rfl
  have hash : ((tapeOf a c).1 i).2.1 = a.table.1 i := rfl
  unfold firstOutput at left
  rw [mode, hash] at left
  cases hr : BellDraw.report a.draw i with
  | none =>
    have quietL : quiet J.U (Mask.forget (widths b) S) L := by
      by_cases hit : .inr () ∈ BellDraw.mask a.draw i
      · simp only [BellDraw.modeX, if_pos hit] at left
        exact left
      · simp only [BellDraw.modeX, if_neg hit, hr] at left
        exact left
    obtain ⟨P,hP⟩ := noise_channel J.U (Mask.forget (widths b) S)
    have hL (M) : L.map M (z,x.2) (z,y.2) =
        I.map (P.map M) x.2 y.2 * (if z = 0 then 1 else 0) := by
      change ReferencePurity.block (L.map M) z z x.2 y.2 = _
      rw [quietL, hP]
      by_cases hz : z = 0 <;> simp [hz, I, id_map]
    have masked : (I.prod P).applyState Y =
        Mask.maskedBell (widths b) J.U J.V (Mask.forget (widths b) S) K := by
      rw [Mask.maskedBell, noise_apply J.U _ P hP, noise_apply J.V K Q hQ]
    have eq := pair P I x.2 y.2 _ hL
    dsimp only at eq
    rw [masked] at eq
    rw [eq]
    by_cases hs : j ∈ BellDraw.switches a.draw
    · by_cases hz : z = 0 <;> by_cases hv : v.2 = 0 <;>
        simp [hs,hz,hv,rawPairEntry,pairEntry,I,S,K]
    · by_cases hz : z = 0 <;> by_cases hv : v = 0 <;>
        simp [hs,hz,hv,rawPairEntry,pairEntry,I,idle_pair,S,K]
  | some t =>
    have empty := BellDraw.eligible a.draw i (by simp [hr])
    simp only [BellDraw.modeX, empty, notMem_empty, if_false, hr] at left
    have hL (M) : L.map M (z,x.2) (z,y.2) =
        (J.Ψ (a.table.1 i) t).map (I.map M) z z * J.χ.matrix x.2 y.2 := by
      change ReferencePurity.block (L.map M) z z x.2 y.2 = _
      rw [left]
      simp [I,id_map]
    have eq := pair I (J.Ψ (a.table.1 i) t) z z _ hL
    have Yeq : (I.prod I).applyState Y =
        Mask.maskedBell (widths b) J.U J.V (Mask.forget (widths b) univ) K := by
      rw [activated_full C.control C.helper J.U J.V J.first K Q hQ]
      exact idle_pair Y
    dsimp only at eq
    rw [Yeq] at eq
    rw [eq]
    by_cases hs : j ∈ BellDraw.switches a.draw
    · by_cases hv : v.2 = 0 <;>
        simp [hs,hv,rawPairEntry,pairEntry,K,jointOutcome,recordPair]
    · by_cases hv : v = 0 <;>
        simp [hs,hv,rawPairEntry,I,K,singleOutcome]

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.ProvisionalBellInput -/
section
/-! # A matched Bell input shared by every provisional implementation -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset Graph Layout ReferencePurity RealPauli
open scoped Classical Matrix Kronecker
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

variable {m k Δ b n : ℕ} {p F : ℝ} {C : Ports b}

/-- Site i of the first register shares a Bell state with site π i of the second. -/
theorem paired_bell_input (b : ℕ) (π : Equiv.Perm (Fin n)) :
    ∃ ρ : QIT.State (PortWord b n × PortWord b n),
      ∀ w v, ρ.matrix w v = ∏ i, (Mask.bellState (total b) 1).matrix
        ((atoms b n w i).1,(atoms b n w (π i)).2)
        ((atoms b n v i).1,(atoms b n v (π i)).2) := by
  exact crossed_state (atoms b n) π (fun _ => Mask.bellState (total b) 1)

/-- The matched state gives the product of pair entries for an arbitrary
fixed flag. The branch itself always uses the original port order. -/
theorem branch_bell_entry (J : Gates C) (a : BellChoice b n) (c : Coins m k)
    (N : Branch b n (Pair b)) (build : AtBlock J a c N) (π : Equiv.Perm (Fin n))
    (ρ : QIT.State (PortWord b n × PortWord b n))
    (entries : ∀ w v, ρ.matrix w v = ∏ i, (Mask.bellState (total b) 1).matrix
      ((atoms b n w i).1,(atoms b n w (π i)).2)
      ((atoms b n v i).1,(atoms b n v (π i)).2))
    (z : PortReports b n) (x y : Fin n → Pair b) :
    (N.applyState ρ).matrix (z,x) (z,y) =
      ∏ t, rawPairEntry J.U J.V J.Φ (J.Ψ (a.table.1 t)) J.χ
        (BellDraw.mask a.draw t) (a.second (π t)) (BellDraw.report a.draw t)
        (decide (π t ∈ BellDraw.switches a.draw)) (z.1 t) (z.2 (π t))
        (rawPairs π x t) (rawPairs π y t) := by
  obtain ⟨M,ports,along⟩ := build
  unfold AtPort at ports
  choose L R left right local_eq using ports
  rw [show M = fun i => parallelRead (L i) (R i) from funext local_eq] at along
  let d := (pairRows (letters b n) (Equiv.refl (Fin n → Pair b))).trans
    (Equiv.piCongrRight fun _ =>
      Equiv.prodProdProdComm (PortData b) (PortData b) (Atom b) (Atom b))
  refine (crossed_parallel (atoms b n) d L R N along π
    (fun _ => (Mask.bellState (total b) 1).matrix) ρ.matrix entries (z,x) (z,y)).trans ?_
  exact prod_congr rfl fun i _ => bell_pair_entry J a c i (π i) (L i) (R (π i))
    (left i) (right (π i)) (z.1 i) (z.2 (π i)) (rawPairs π x i) (rawPairs π y i)

/-- The same input works for all gates and provisional channels.
In particular, it is chosen independently of every flag. -/
theorem provisional_bell_input (r : BellPlan m k Δ b p F) :
    ∃ ρ : QIT.State (PortWord b r.n × PortWord b r.n),
    ∀ {C : Ports b} {valid : C.Valid p} (g : OfferGraph k Δ) (h : OfferGraph r.n Δ)
    (_used : r.Uses h) (_edges : r.H = g.H) (_sites : r.V = g.S)
    (_hp : p ∈ Set.Ioc (0:ℝ) (1/10)) (_adm : (Δ:ℝ) * p^5 ≤ rawRate p / 2)
    (up : Switching.Law r.n (3/5)) (act sw : Switching.Law r.n p)
    (_hu : ∀ S, up.mass S = ∏ j, if j ∈ S then (3:ℝ)/5 else 1-3/5)
    (_ha : ∀ S, act.mass S = ∏ j, if j ∈ S then p else 1-p)
    (_hs : ∀ S, sw.mass S = ∏ j, if j ∈ S then p else 1-p)
    (J : Gates C) (P : Provisional J valid r h up act sw)
    (nn : ∀ K : Keeps r.n, 0 ≤ keepMass p K) (one : ∑ K : Keeps r.n, keepMass p K = 1),
    Nonempty (BellBlock m k Δ b p (stageValue b g p) F
      (comparisonEntropy r (P.channel.applyState ρ) nn one)) := by
  obtain ⟨ρ,entries⟩ := paired_bell_input b r.π
  refine ⟨ρ,?_⟩
  intro C valid g h used edges sites hp adm up act sw hu ha hs J P nn one
  refine provisional_output_block r g h used edges sites hp adm up act sw hu ha hs J P ρ nn one ?_
  intro i
  exact branch_bell_entry J (chosen C valid i) (initialCoins i) (P.branch i) (P.build i)
    r.π ρ entries

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.BellJointLaw -/
section
/-! # The measured law of the matched Bell input -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset Graph Layout ReferencePurity RealPauli
open scoped Classical Matrix Kronecker
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

variable {b n : ℕ}

private theorem bell_coefficient (i k j l : Atom b) :
    (Mask.bellState (total b) 1).matrix (i,k) (j,l) =
      if k = i then (if l = j then (Fintype.card (Atom b) : ℂ)⁻¹ else 0) else 0 := by
  let r := Real.sqrt (1 / (Fintype.card (Atom b) : ℝ))
  have rr : (r : ℂ) * (r : ℂ) = (Fintype.card (Atom b) : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, show r * r = 1 / (Fintype.card (Atom b) : ℝ)
      from Real.mul_self_sqrt (by positivity)]
    simp
  change ((r : ℂ) * W (0 : Survival.Label (total b) 1) i k) *
    star ((r : ℂ) * W (0 : Survival.Label (total b) 1) j l) = _
  by_cases h : k = i <;> by_cases g : l = j <;>
    simp [W_zero, h, g, Ne.symm, rr]

private theorem real_payload (C : Ports b) (x : Word b) (i j : Atom b) :
    payloadProjector C.control C.helper x j i = payloadProjector C.control C.helper x i j := by
  have realW (z : Survival.Label (total b) 1) : star (W z j i) = W z j i := by
    rw [W_apply]
    split <;> simp
  have adj := congrArg (fun M => M i j) (payload_projector_adjoint C.control C.helper x)
  change star (payloadProjector C.control C.helper x j i) = _ at adj
  rw [← adj]
  simp only [payloadProjector, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
    star_mul, star_sum, star_inv₀, star_natCast, sign_star, realW, mul_comm]

private theorem payload_dimension (C : Ports b) (x : Word b) :
    (payloadProjector C.control C.helper x).trace =
      (Fintype.card (Word b) : ℂ)⁻¹ * Fintype.card (Atom b) := by
  unfold payloadProjector
  rw [Matrix.trace_smul,Matrix.trace_sum,sum_eq_single_of_mem 0 (mem_univ _)]
  · rw [show payload ((0 : Word b),0) = 0 by simp [payload],map_zero,W_zero]
    simp [dot, Atom]
  · intro v _ hv
    have ne : physical C.control C.helper (payload (v,0)) ≠ 0 := by
      intro eq
      have old := (physical C.control C.helper).injective (eq.trans (map_zero _).symm)
      have label : payload (v,0) (.inr ()) = (v,0) := (Graph.join b).symm_apply_apply _
      rw [old] at label
      exact hv (congrArg Prod.fst label.symm)
    rw [Matrix.trace_smul,W_trace_zero _ ne,smul_zero]

/-- Measuring the same real payload sectors on the two sides of a Bell
pair returns one common uniform word. -/
theorem bell_atom_trace (C : Ports b) (x y : Word b) :
    ((Mask.bellState (total b) 1).matrix * atomEffect C (x,y)).trace =
      if x = y then (Fintype.card (Word b) : ℂ)⁻¹ else 0 := by
  let P := payloadProjector C.control C.helper
  have tr : ((Mask.bellState (total b) 1).matrix * atomEffect C (x,y)).trace =
      (Fintype.card (Atom b) : ℂ)⁻¹ * (P x * P y).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      atomEffect, Matrix.kroneckerMap_apply, bell_coefficient, ite_mul, zero_mul,
      mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · refine sum_congr rfl fun j _ => ?_
      rw [sum_eq_single_of_mem j (mem_univ _)]
      · simp only [if_true, P]
        rw [real_payload C x i j]
      · intro l _ h
        simp [h]
    · intro k _ h
      simp [h]
  rw [tr, show P x * P y = _ from payload_projector_mul C.control C.helper x y]
  by_cases e : x = y
  · rw [if_pos e, if_pos e, payload_dimension, mul_left_comm]
    have ne : (Fintype.card (Atom b) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [inv_mul_cancel₀ ne,mul_one]
  · simp [e]

private theorem factor_trace {X A : Type} [Fintype X] [Fintype A]
    (e : X ≃ (Fin n → A)) (M N : Matrix X X ℂ) (R S : Fin n → Matrix A A ℂ)
    (hm : ∀ u v, M u v = ∏ i, R i (e u i) (e v i))
    (hn : ∀ u v, N u v = ∏ i, S i (e u i) (e v i)) :
    (M * N).trace = ∏ i, (R i * S i).trace := by
  let f (i : Fin n) (z : A × A) := R i z.1 z.2 * S i z.2 z.1
  have each (i : Fin n) : (R i * S i).trace = ∑ z, f i z := by
    rw [Fintype.sum_prod_type]
    rfl
  simp_rw [each]
  rw [Fintype.prod_sum f, ← (pairRows e e).sum_comp (fun w => ∏ i, f i (w i)),
    Fintype.sum_prod_type]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hm, hn, f, pairRows,
    Equiv.coe_fn_mk, prod_mul_distrib]

private theorem crossed_effect (C : Ports b) (π : Equiv.Perm (Fin n))
    (x y : Rows b n) (u v : PortWord b n × PortWord b n) :
    jointEffect C (x,y) u v = ∏ i, atomEffect C (x i,y (π i))
      ((atoms b n u i).1,(atoms b n u (π i)).2)
      ((atoms b n v i).1,(atoms b n v (π i)).2) := by
  rw [atom_factors]
  simp only [atomEffect, Matrix.kroneckerMap_apply, symbols, pairRows, Equiv.coe_fn_mk,
    Equiv.refl_apply, prod_mul_distrib]
  exact congrArg (_ * ·) (Equiv.prod_comp π (fun j => payloadProjector C.control C.helper
    (y j) (atoms b n u j).2 (atoms b n v j).2)).symm

/-- For every realization of the measurement, the arrays are a single
uniform array and its matched permutation. -/
theorem bell_joint_law (C : Ports b) (π : Equiv.Perm (Fin n))
    (ρ : QIT.State (PortWord b n × PortWord b n))
    (entries : ∀ w v, ρ.matrix w v = ∏ i, (Mask.bellState (total b) 1).matrix
      ((atoms b n w i).1,(atoms b n w (π i)).2)
      ((atoms b n v i).1,(atoms b n v (π i)).2))
    (E : QIT.Ensemble (Rows b n) (PortWord b n)) (read : C.Reads ρ E) :
    jointLaw C E = law (fun _ : Rows b n => (Fintype.card (Rows b n) : ℝ)⁻¹)
      (fun x => (x, x ∘ π.symm)) := by
  funext z
  obtain ⟨x,y⟩ := z
  let e := pairRows (portRows b n) ((portRows b n).trans
    (Equiv.arrowCongr π.symm (Equiv.refl (Atom b))))
  have main : jointLaw C E (x,y) =
      (∏ i, if x i = y (π i) then (Fintype.card (Word b) : ℂ)⁻¹ else 0).re := by
    change C.arrayLaw E x y = _
    rw [C.joint_trace ρ E read x y]
    have tr := factor_trace e ρ.matrix (jointEffect C (x,y))
      (fun _ => (Mask.bellState (total b) 1).matrix)
      (fun i => atomEffect C (x i,y (π i))) entries (crossed_effect C π x y)
    simp_rw [bell_atom_trace] at tr
    exact congrArg Complex.re tr
  rw [main, law, sum_eq_single_of_mem x (mem_univ _)]
  · by_cases h : x ∘ π.symm = y
    · subst y
      simp only [Function.comp_apply, Equiv.symm_apply_apply, if_true,
        prod_const, card_univ, Rows, Fintype.card_fun, Nat.cast_pow, inv_pow]
      simp only [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_inv, Complex.ofReal_re]
    · obtain ⟨i,hi⟩ : ∃ i, x i ≠ y (π i) := by
        by_contra! hall
        apply h
        funext i
        simp [hall (π.symm i)]
      rw [prod_eq_zero (mem_univ i) (if_neg hi)]
      simp [h]
  · intro a _ ha
    simp [ha]

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.ProvisionalBellLaw -/
section
/-! # A common witness for the comparison entropy and the replacement law -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset Graph Layout ReferencePurity RealPauli
open scoped Classical Matrix Kronecker
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

variable {m k Δ b : ℕ} {p F : ℝ}

/-- Choose one input before choosing the implementation. Every realization
of its measurement yields the same matched law on the two arrays. -/
theorem provisional_bell_law (r : BellPlan m k Δ b p F) :
    ∃ ρ : QIT.State (PortWord b r.n × PortWord b r.n),
    ∀ C : Ports b, (∃ E, C.Reads ρ E) ∧
      (∀ E, C.Reads ρ E → jointLaw C E =
        law (fun _ : Rows b r.n => (Fintype.card (Rows b r.n) : ℝ)⁻¹)
          (fun x => (x, x ∘ r.π.symm))) ∧
    ∀ {valid : C.Valid p} (g : OfferGraph k Δ) (h : OfferGraph r.n Δ)
    (_used : r.Uses h) (_edges : r.H = g.H) (_sites : r.V = g.S)
    (_hp : p ∈ Set.Ioc (0:ℝ) (1/10)) (_adm : (Δ:ℝ) * p^5 ≤ rawRate p / 2)
    (up : Switching.Law r.n (3/5)) (act sw : Switching.Law r.n p)
    (_hu : ∀ S, up.mass S = ∏ j, if j ∈ S then (3:ℝ)/5 else 1-3/5)
    (_ha : ∀ S, act.mass S = ∏ j, if j ∈ S then p else 1-p)
    (_hs : ∀ S, sw.mass S = ∏ j, if j ∈ S then p else 1-p)
    (J : Gates C) (P : Provisional J valid r h up act sw)
    (nn : ∀ K : Keeps r.n, 0 ≤ keepMass p K) (one : ∑ K : Keeps r.n, keepMass p K = 1),
    Nonempty (BellBlock m k Δ b p (stageValue b g p) F
      (comparisonEntropy r (P.channel.applyState ρ) nn one)) := by
  obtain ⟨ρ,entries⟩ := paired_bell_input b r.π
  refine ⟨ρ,?_⟩
  intro C
  refine ⟨C.first_measurement ρ, bell_joint_law C r.π ρ entries, ?_⟩
  intro valid g h used edges sites hp adm up act sw hu ha hs J P nn one
  refine provisional_output_block r g h used edges sites hp adm up act sw hu ha hs J P ρ nn one ?_
  intro i
  exact branch_bell_entry J (chosen C valid i) (initialCoins i) (P.branch i) (P.build i)
    r.π ρ entries

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.BellRejection -/
section
/-! # Rejection under the matched uniform law -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

/-- Restricting the uniform row to the queried representatives preserves
the test, including repeated queries and empty words. -/
theorem bell_rejection {b m k Δ : ℕ} {p F : ℝ} (r : BellPlan m k Δ b p F)
    (T : PermutationTest) (reps : Fin T.queries → Option (Fin k)) :
    (∑ z, law (fun _ : Rows b r.n => (Fintype.card (Rows b r.n) : ℝ)⁻¹)
      (fun x => (x, x ∘ r.π.symm)) z * Repair.rejection T reps (agrees r.e z)) =
      Repair.pairRejection T reps r.σ (2^b) := by
  let U := Repair.repSet T reps
  let B := (PermutationTest.Site m × {s : Fin k // s ∉ U}) → Fin (2^b)
  let enc : Word b ≃ Fin (2^b) := Fintype.equivFinOfCardEq (by simp [Word,ZMod.card])
  let E : Rows b r.n ≃ Repair.Labels m U (2^b) × B :=
    { toFun := fun x => (fun i => enc (x (r.e (i.1,i.2.val))),
                         fun i => enc (x (r.e (i.1,i.2.val))))
      invFun := fun X a =>
        let i := r.e.symm a
        enc.symm (if h : i.2 ∈ U then X.1 (i.1,⟨i.2,h⟩) else X.2 (i.1,⟨i.2,h⟩))
      left_inv := by
        intro x
        funext a
        dsimp only
        split <;> simp
      right_inv := by
        intro X
        refine Prod.ext ?_ ?_ <;> funext i <;> simp [i.2.property] }
  let f (Y : Repair.Labels m U (2^b)) := Repair.rejection T reps (Repair.pairBits U r.σ Y)
  have same (x : Rows b r.n) : Repair.rejection T reps (agrees r.e (x,x ∘ r.π.symm)) =
      f (E x).1 := by
    have bits (v : PermutationTest.Site m) :
        Repair.readBits T reps (agrees r.e (x,x ∘ r.π.symm)) v =
          Repair.readBits T reps (Repair.pairBits U r.σ (E x).1) v := by
      funext j
      cases hj : reps j with
      | none => simp [Repair.readBits,hj]
      | some s =>
        have hs : s ∈ U := mem_biUnion.mpr ⟨j,mem_univ _,by simp [hj]⟩
        simp only [Repair.readBits,hj]
        change agrees r.e (x,x ∘ r.π.symm) (v,s) = Repair.pairBits U r.σ (E x).1 (v,s)
        simp [agrees, BellPlan.π, Repair.typed, Repair.pairBits, hs, E]
    simp only [f,Repair.rejection,bits]
  have factor : (∑ x, f (E x).1) = (Fintype.card B : ℝ) * ∑ Y, f Y := by
    rw [Equiv.sum_comp E (fun X => f X.1), Fintype.sum_prod_type]
    simp [mul_sum]
  simp only [law, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, if_true, same, ← mul_sum]
  rw [factor, Fintype.card_congr E, Fintype.card_prod, Nat.cast_mul]
  change _ = (∑ Y, f Y) / (Fintype.card (Repair.Labels m U (2^b)) : ℝ)
  have hB : (Fintype.card B : ℝ) ≠ 0 := by positivity
  rw [mul_inv, ← mul_assoc, mul_assoc _ (Fintype.card B : ℝ)⁻¹, inv_mul_cancel₀ hB,
    mul_one, div_eq_inv_mul]


end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.ExplicitStages -/
section
/-! # Fixed reference loss and prescribed gates for the matched stages -/

namespace Noncomputability.Sampling.Pivot
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000

theorem plans_with_loss {k Δ b : ℕ} (g : OfferGraph k Δ)
    (R : PermutationTest.Relations (Fin k)) (cycles : R.ShortCycles)
    (types : ∀ i j, (i,j) ∈ g.H ↔ R.Arrow i j) (even : 2 ∣ b)
    {p : ℝ} (hp : p ∈ Set.Ioc (0:ℝ) (1/10)) (adm : (Δ:ℝ) * p^5 ≤ rawRate p / 2) :
    let F := identityLoss g p
    ∀ (m : ℕ) (σ : Fin k → PermutationTest.Perm m),
      R.D₂ σ = 0 → R.D₃ σ = 0 →
      ∃ (r : BellPlan m k Δ b p F) (h : OfferGraph r.n Δ),
        r.R = R ∧ r.H = g.H ∧ r.V = g.S ∧ r.σ = σ ∧ r.Uses h := by
  obtain ⟨_,plan⟩ := plans_from_graph g R cycles types even hp adm
  obtain ⟨B,_,_,_,_⟩ := paired_source (b := b) (1 : Equiv.Perm (Fin k))
  let U := g.test B p typeShare
  have share (i : Fin k) : typeShare i ∈ Set.Icc (0:ℝ) 1 := OfferGraph.mark_range id i
  intro F m σ pair triple
  obtain ⟨r,h,rel,edges,sites,perm,used⟩ := plan m σ pair triple
  -- Replace only the one-site reference. Its prescribed widths are unchanged.
  have left (i) : meanFraction r.U.p i = meanFraction U.p i :=
    (r.initial i).trans (g.typed_widths B p id i).1.symm
  have right (i) : meanFraction r.U.r i = meanFraction U.r i :=
    (r.other i).trans (g.typed_widths B p id i).2.symm
  let s : BellPlan m k Δ b p F :=
    { r with
      D₀ := Tables b k × Rows b k, fd₀ := inferInstance, U := U
      single := g.valid B p typeShare even hp adm share
      identity := rfl
      reference := by rw [edges]; exact g.exact_arrows B p typeShare
      left := fun i => (r.left i).trans (left i.2)
      right := fun i => (r.right i).trans (right i.2)
      first := fun i => (r.first i).trans_eq (left i)
      initial := fun i => (g.typed_widths B p id i).1
      other := fun i => (g.typed_widths B p id i).2
      rate := by intro i hi; rw [r.rate i hi, left, right] }
  exact ⟨s,h,rel,edges,sites,perm,used⟩

end Noncomputability.Sampling.Pivot

namespace Noncomputability.Layout.Ports
open Graph Control Sharing Switching ReferencePurity RealPauli Finset Nonadditivity Channels FlagEntropy
open Sampling.Pivot Sampling.Pivot.ReportDraw PermutationTest
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 7500000

/-- The Bell input works for every implementation of the same provisional
plan. Its readout has the canonical rejection probability. The converse
uses that plan and implementation on an arbitrary joint pure input. -/
theorem explicit_stages (L : PermutationTest) :
    ∃ (k : ℕ) (G : OfferGraph k k) (reps : Fin L.queries → Option (Fin k)),
      0 < k ∧ G.S = Repair.repSet L reps ∧
      G.S.card = (Repair.repSet L (Canonical.representatives L)).card ∧
      ∀ (b : ℕ) (p : ℝ), 2 ∣ b → 0 < p → p ≤ 1/(20*(1+17090328)) →
        (k:ℝ) * p^5 ≤ rawRate p / 2 →
      let F := identityLoss G p
      ∀ (C : Ports b) (valid : C.Valid p) (J : Gates C),
      ∀ (m : ℕ) (σ : Canonical.Vertex L → Perm m),
        (Canonical.network L).D₂ σ = 0 → (Canonical.network L).D₃ σ = 0 →
      ∃ (r : BellPlan m k k b p F) (h : OfferGraph r.n k)
        (up : Switching.Law r.n (3/5)) (act : Switching.Law r.n p)
        (nn : ∀ K : Keeps r.n, 0 ≤ keepMass p K)
        (one : ∑ K : Keeps r.n, keepMass p K = 1)
        (ρ : QIT.State (PortWord b r.n × PortWord b r.n)),
        r.Uses h ∧ r.H = G.H ∧ r.V = G.S ∧
        (∀ d, Repair.pairRejection L reps r.σ d =
          Repair.pairRejection L (Canonical.representatives L) σ d) ∧
        (∀ S, up.mass S = ∏ j, if j ∈ S then (3:ℝ)/5 else 1-3/5) ∧
        (∀ S, act.mass S = ∏ j, if j ∈ S then p else 1-p) ∧
        initialValue r h up act act = stageValue b G p ∧
        Nonempty (Provisional J valid r h up act act) ∧
        (∃ E, C.Reads ρ E) ∧
        (∀ E, C.Reads ρ E →
          (∑ z, jointLaw C E z * Repair.rejection L reps (agrees r.e z)) =
            Repair.pairRejection L (Canonical.representatives L) σ (2^b)) ∧
        (∀ P : Provisional J valid r h up act act,
          Nonempty (BellBlock m k k b p (stageValue b G p) F
            (comparisonEntropy r (P.channel.applyState ρ) nn one))) ∧
        ∀ (P : Provisional J valid r h up act act)
          (v : Mask.PairRows (total b*r.n) 1 → ℂ) (hv : ∑ i, Complex.normSq (v i) = 1),
          let τ := toState (pureState v hv)
          (∃ E, C.Reads τ E) ∧
          ∀ E, C.Reads τ E → ∀ ξ S : ℝ,
          Nonempty (Sampling.ReplacementBlock m ξ (b*p^31)
            (comparisonEntropy r (P.channel.applyState τ) nn one)
            (∑ z, jointLaw C E z * Repair.rejection L reps (agrees r.e z)) S) →
          Nonempty (ReadoutBlock L m k k b p (stageValue b G p) F ξ S) := by
  obtain ⟨k,f,g,hk,_,_,_,covers,cycles,card,compat⟩ := Canonical.numbered_types L
  let R := (Canonical.network L).relabel f
  let reps := Option.map f ∘ Canonical.representatives L
  let H : Finset (Fin k × Fin k) := univ.filter fun z => R.Arrow z.1 z.2
  have types (i j) : (i,j) ∈ H ↔ R.Arrow i j := by simp [H]
  let G : OfferGraph k k :=
    { H := H, S := Repair.repSet L reps
      apart := fun i _ e => cycles.loopless i ((types i i).mp e)
      outdeg := fun _ => (card_le_univ _).trans (Fintype.card_fin _).le
      indeg := fun _ => (card_le_univ _).trans (Fintype.card_fin _).le }
  refine ⟨k,G,reps,hk,rfl,card,?_⟩
  intro b p even pos small adm
  have hp : p ∈ Set.Ioc (0:ℝ) (1/10) := ⟨pos,small.trans (by norm_num)⟩
  have unit : p ≤ 1 := hp.2.trans (by norm_num)
  intro F C valid J m σ pair triple
  obtain ⟨r,h,rel,edges,sites,perm,used⟩ := plans_with_loss G R cycles types even hp adm m (σ ∘ g)
    ((compat m σ 1).1.trans pair) ((compat m σ 1).2.1.trans triple)
  obtain ⟨up,hu⟩ := independent_law r.n (3/5) (by norm_num) (by norm_num)
  obtain ⟨act,ha⟩ := independent_law r.n p pos.le unit
  obtain ⟨nn,one⟩ := keep_valid r.n p ⟨pos.le,unit⟩
  have value := stage_value r G h used edges sites hp adm up act act hu ha ha
  have rejection (d) : Repair.pairRejection L reps r.σ d =
      Repair.pairRejection L (Canonical.representatives L) σ d := by
    rw [perm]
    exact (compat m σ d).2.2
  obtain ⟨ρ,bell⟩ := provisional_bell_law r
  obtain ⟨read,matched,block⟩ := bell C
  refine ⟨r,h,up,act,nn,one,ρ,used,edges,sites,rejection,hu,ha,value,
    provisional_exists J valid r h up act act used hp adm,read,?_,?_,?_⟩
  · intro E measured
    rw [matched E measured, bell_rejection r L reps, rejection]
  · intro P
    exact block G h used edges sites hp adm up act act hu ha ha J P nn one
  intro P v hv ρ
  refine ⟨(C.branch_sampling valid r h used pos small adm up act act hu ha ha J P v hv).1,?_⟩
  intro E read ξ S replace
  rw [← value]
  exact C.branch_block valid r h used G edges sites pos small adm (f ∘ Canonical.generator L)
    reps (by rw [rel]; exact covers) sites up act act hu ha ha J P v hv E read
    (nn := nn) (one := one) replace

end Noncomputability.Layout.Ports
end

/- Noncomputability.RawNetworkModel -/
section
/-! # A list representation of the canonical relations -/

namespace Noncomputability.PermutationTest.Canonical.Raw

abbrev Letter := ℕ × Bool
abbrev W := List Letter
abbrev Sym := W × Bool
abbrev Label := Option (W × ℕ × Bool) × Sym
abbrev Net := List (ℕ × ℕ) × List (ℕ × ℕ × ℕ)

def base (a : Sym) := Encodable.encode ((none,a) : Label)
def occ (key : W) (a : Sym) (j : ℕ) :=
  Encodable.encode ((some (key,j,false),a) : Label)
def aux (key : W) (a : Sym) (j : ℕ) :=
  Encodable.encode ((some (key,j,true),a) : Label)

def inverse (key : W) (a b : Sym) : Net :=
  ([(occ key a 0, occ key b 1),
    (occ key a 0, aux key a 0), (aux key a 0, base a),
    (occ key b 1, aux key b 1), (aux key b 1, base b)], [])

def triple (key : W) (a b c : Sym) : Net :=
  ([(occ key a 2, aux key a 2), (aux key a 2, base a),
    (occ key b 3, aux key b 3), (aux key b 3, base b),
    (occ key c 4, aux key c 4), (aux key c 4, base c)],
    [(occ key a 2, occ key b 3, occ key c 4)])

def join (r s : Net) : Net := (r.1 ++ s.1, r.2 ++ s.2)

def product (u w : W) : Net :=
  let k := u ++ w
  join (triple k (u,false) (w,false) (k,true)) (inverse k (k,false) (k,true))

def single (a : Letter) : Net :=
  if a.2 then inverse [a] ([(a.1,false)],false) ([a],false) else ([],[])

def checks : W → Net
  | [] => ([],[])
  | [a] => single a
  | a :: b :: w => join (single a) (join (checks (b :: w)) (product [a] (b :: w)))

def net (s : TestCode) : Net :=
  (s.2.1.flatMap (fun w => (checks w).1), s.2.1.flatMap (fun w => (checks w).2))

def reps (s : TestCode) : List (Option ℕ) :=
  s.2.1.map fun w => if w = [] then none else some (base (w,false))

def arrows (s : TestCode) : List (ℕ × ℕ) :=
  (net s).1.flatMap (fun e => [e,e.swap]) ++
    (net s).2.flatMap (fun t => [(t.1,t.2.1), (t.2.1,t.2.2), (t.2.2,t.1)])

def labels (s : TestCode) : List ℕ :=
  (arrows s).flatMap (fun e => [e.1,e.2]) ++ (reps s).filterMap id

/-- One more than the sum suffices even for the empty list. -/
def size (s : TestCode) := (labels s).sum + 1

def edge (z : (TestCode × ℕ) × ℕ) : Bool :=
  decide ((z.1.2,z.2) ∈ arrows z.1.1)

def site (z : TestCode × ℕ) : Bool :=
  decide (some z.2 ∈ reps z.1)

def reference (z : TestCode × ℕ) : Option ℕ :=
  (reps z.1)[z.2]?.join

variable {T : PermutationTest}

def word (w : Word T) : W := w.map fun a => (a.1.val,a.2)

def vertex : Vertex T → ℕ
  | .symbol (w,b) => base (word w,b)
  | .occurrence key (w,b) j h =>
    Encodable.encode ((some (word key,j.val,h),(word w,b)) : Label)

def index (s : TestCode) (v : Vertex T) : Fin (size s) :=
  ⟨vertex v % size s, Nat.mod_lt _ (Nat.succ_pos _)⟩

end Noncomputability.PermutationTest.Canonical.Raw
end

/- Noncomputability.RawCorrect -/
section
/-! # Correctness of the list representation of canonical relations -/

namespace Noncomputability.PermutationTest.Canonical.Raw
variable {T : PermutationTest} {s : TestCode}

private theorem word_injective : Function.Injective (word (T := T)) := by
  apply List.map_injective_iff.mpr
  rintro ⟨a,b⟩ ⟨c,d⟩
  simp [Fin.val_inj]

theorem vertex_injective (T : PermutationTest) : Function.Injective (vertex (T := T)) := by
  rintro (⟨w,b⟩ | ⟨k,⟨w,b⟩,i,h⟩) (⟨v,c⟩ | ⟨t,⟨v,c⟩,j,r⟩) <;>
    simp [vertex, base, Encodable.encode_inj, word_injective.eq_iff, Fin.val_inj]
  exact fun hk hi hh hw hb => ⟨hk,⟨hw,hb⟩,hi,hh⟩

private def decode (r : Net) : Relations ℕ := ⟨r.1.toFinset,r.2.toFinset⟩

private theorem merge_eq {r s : Net} {R S : Network T}
    (hr : decode r = R.relabel vertex) (hs : decode s = S.relabel vertex) :
    decode (join r s) = (R.merge S).relabel vertex := by
  calc
    _ = (decode r).merge (decode s) := by simp [decode, join, Relations.merge]
    _ = _ := by rw [hr,hs]; simp [Relations.merge, Relations.relabel, Finset.image_union]

private theorem inverse_eq (k : Word T) (a b : Symbol T) :
    decode (inverse (word k) (word a.1,a.2) (word b.1,b.2)) =
      (inverseChecks k a b).relabel vertex := by
  rcases a with ⟨u,i⟩
  rcases b with ⟨w,j⟩
  simp only [decode, inverse, inverseChecks, Relations.relabel, List.toFinset_cons,
    List.toFinset_nil, Finset.image_insert, Finset.image_singleton, Finset.image_empty]
  rfl

private theorem triple_eq (k : Word T) (a b c : Symbol T) :
    decode (triple (word k) (word a.1,a.2) (word b.1,b.2) (word c.1,c.2)) =
      (tripleChecks k a b c).relabel vertex := by
  rcases a with ⟨u,i⟩
  rcases b with ⟨w,j⟩
  rcases c with ⟨v,t⟩
  simp only [decode, triple, tripleChecks, Relations.relabel, List.toFinset_cons,
    List.toFinset_nil, Finset.image_insert, Finset.image_singleton]
  rfl

private theorem product_eq (u w : Word T) :
    decode (product (word u) (word w)) = (productChecks u w).relabel vertex := by
  have h : word u ++ word w = word (u ++ w) := (List.map_append ..).symm
  dsimp only [product, productChecks]
  rw [h]
  exact merge_eq (triple_eq (u ++ w) (u,false) (w,false) (u ++ w,true))
    (inverse_eq (u ++ w) (u ++ w,false) (u ++ w,true))

private theorem single_eq (a : T.Letter) :
    decode (single (a.1.val,a.2)) = (letterChecks a).relabel vertex := by
  rcases a with ⟨i,_|_⟩
  · simp [single, letterChecks, decode, Relations.relabel]
  · exact inverse_eq [(i,true)] ([(i,false)], false) ([(i,true)], false)

private theorem checks_eq (w : Word T) :
    decode (checks (word w)) = (Canonical.checks w).relabel vertex := by
  induction w using Canonical.checks.induct with
  | case1 => simp [word, checks, Canonical.checks, decode, Relations.relabel]
  | case2 a => exact single_eq a
  | case3 a b w ih =>
    exact merge_eq (single_eq a) (merge_eq ih (product_eq [a] (b::w)))

private theorem flat_eq {α β : Type} [DecidableEq α] [DecidableEq β]
    (h : EncodesTest s T) (L : W → List β) (R : Word T → Finset α) (f : α → β)
    (ok : ∀ w, (L (word w)).toFinset = (R w).image f) :
    (s.2.1.flatMap L).toFinset =
      (Finset.univ.biUnion fun i => R (T.words i)).image f := by
  rw [show s.2.1 = List.ofFn (fun i => word (T.words i)) from h.2.1, Finset.biUnion_image]
  ext y
  simp only [List.mem_toFinset, List.mem_flatMap, List.mem_ofFn, Finset.mem_biUnion,
    Finset.mem_univ, true_and, ← ok]
  simp

theorem net_pairs (h : EncodesTest s T) :
    (net s).1.toFinset = ((network T).relabel vertex).pairs :=
  flat_eq h (fun w => (checks w).1) (fun w => (Canonical.checks w).pairs)
    (fun e => (vertex e.1,vertex e.2)) (fun w => congrArg Relations.pairs (checks_eq w))

theorem net_triples (h : EncodesTest s T) :
    (net s).2.toFinset = ((network T).relabel vertex).triples :=
  flat_eq h (fun w => (checks w).2) (fun w => (Canonical.checks w).triples)
    (fun e => (vertex e.1,vertex e.2.1,vertex e.2.2))
    (fun w => congrArg Relations.triples (checks_eq w))

theorem reps_eq (h : EncodesTest s T) :
    reps s = List.ofFn (fun i => Option.map vertex (representatives T i)) := by
  rw [reps, h.2.1, List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  simp only [Function.comp_apply, representatives]
  cases T.words i <;> rfl

end Noncomputability.PermutationTest.Canonical.Raw
end

/- Noncomputability.RawArrows -/
section
namespace Noncomputability.PermutationTest

namespace Relations

/-- A relabelled dart runs in either direction of a pair or along one
of the three directed steps of a triple. -/
private theorem arrow_forms {V W : Type} (R : Relations V) (f : V → W) (x y : W) :
    (∃ u v, R.Arrow u v ∧ f u = x ∧ f v = y) ↔
      (∃ e ∈ R.pairs, (x,y) = (f e.1,f e.2) ∨ (x,y) = (f e.2,f e.1)) ∨
      (∃ t ∈ R.triples, (x,y) = (f t.1,f t.2.1) ∨ (x,y) = (f t.2.1,f t.2.2) ∨
        (x,y) = (f t.2.2,f t.1)) := by
  have step : (∃ u v, R.Arrow u v ∧ f u = x ∧ f v = y) ↔
      ∃ d : R.Dart, (x,y) = Prod.map f f (R.endpoints d) := by
    constructor
    · rintro ⟨u,v,⟨d,hd⟩,rfl,rfl⟩
      exact ⟨d, by rw [hd]; rfl⟩
    · rintro ⟨d,hd⟩
      exact ⟨_,_,⟨d,rfl⟩,congrArg Prod.fst hd.symm,congrArg Prod.snd hd.symm⟩
  rw [step]
  constructor
  · rintro ⟨d,hd⟩
    cases d with
    | forward p => exact .inl ⟨_,p.property,.inl hd⟩
    | backward p => exact .inl ⟨_,p.property,.inr hd⟩
    | first t => exact .inr ⟨_,t.property,.inl hd⟩
    | second t => exact .inr ⟨_,t.property,.inr (.inl hd)⟩
    | third t => exact .inr ⟨_,t.property,.inr (.inr hd)⟩
  · rintro (⟨p,hp,h|h⟩|⟨t,ht,h|h|h⟩)
    · exact ⟨.forward ⟨p,hp⟩,h⟩
    · exact ⟨.backward ⟨p,hp⟩,h⟩
    · exact ⟨.first ⟨t,ht⟩,h⟩
    · exact ⟨.second ⟨t,ht⟩,h⟩
    · exact ⟨.third ⟨t,ht⟩,h⟩

theorem arrow_relabel_iff {V W : Type} [DecidableEq W] (R : Relations V) (f : V → W)
    (x y : W) :
    (R.relabel f).Arrow x y ↔ ∃ u v, R.Arrow u v ∧ f u = x ∧ f v = y := by
  rw [arrow_forms R f]
  simpa [relabel, Finset.exists_mem_image] using arrow_forms (R.relabel f) id x y

theorem recovers_of_arrows {V W : Type} (R : Relations V) (f : V → W) (g : W → V)
    (h : ∀ x y, R.Arrow x y → g (f x) = x ∧ g (f y) = y) :
    R.Recovers f g := by
  constructor
  · intro e he
    exact h _ _ ⟨.forward ⟨e,he⟩,rfl⟩
  · intro t ht
    exact ⟨(h _ _ ⟨.first ⟨t,ht⟩,rfl⟩).1, h _ _ ⟨.second ⟨t,ht⟩,rfl⟩⟩

end Relations

namespace Canonical.Raw

theorem arrows_iff {s : TestCode} (R : Relations ℕ)
    (pairs : (net s).1.toFinset = R.pairs) (triples : (net s).2.toFinset = R.triples)
    (x y : ℕ) : (x,y) ∈ arrows s ↔ R.Arrow x y := by
  have forms := (Relations.arrow_forms R id x y).symm
  rw [← pairs, ← triples] at forms
  simpa [arrows, Prod.swap] using forms

end Canonical.Raw

end Noncomputability.PermutationTest
end

/- Noncomputability.RawIndex -/
section
/-! # Correctness of the explicit finite numbering -/

namespace Noncomputability.PermutationTest.Canonical.Raw
open Finset
open scoped Classical
set_option maxHeartbeats 3000000

variable {s : TestCode} {T : PermutationTest}

private theorem index_eq {v : Vertex T} (hv : vertex v ∈ labels s) :
    (index s v).val = vertex v := by
  have le : ∀ L : List ℕ, vertex v ∈ L → vertex v ≤ L.sum := by
    intro L
    induction L with
    | nil => simp
    | cons a L ih =>
      rw [List.mem_cons,List.sum_cons]
      rintro (e|h)
      · exact e.le.trans (Nat.le_add_right _ _)
      · exact (ih h).trans (Nat.le_add_left _ _)
  exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le (le _ hv))

private theorem edge_iff (h : EncodesTest s T) (x y : ℕ) :
    (x,y) ∈ arrows s ↔ ∃ u v, (network T).Arrow u v ∧ vertex u = x ∧ vertex v = y :=
  (arrows_iff _ (net_pairs h) (net_triples h) x y).trans
    ((network T).arrow_relabel_iff vertex x y)

private theorem ends (h : EncodesTest s T) {u v : Vertex T} (a : (network T).Arrow u v) :
    (index s u).val = vertex u ∧ (index s v).val = vertex v := by
  have ha := (edge_iff h _ _).mpr ⟨u,v,a,rfl,rfl⟩
  constructor <;> apply index_eq <;> exact List.mem_append.mpr
    (Or.inl (List.mem_flatMap.mpr ⟨_,ha,by simp⟩))

private theorem rep_index (h : EncodesTest s T) {i : Fin T.queries} {v : Vertex T}
    (e : representatives T i = some v) : (index s v).val = vertex v := by
  apply index_eq
  refine List.mem_append.mpr (Or.inr (List.mem_filterMap.mpr ⟨some (vertex v),?_,rfl⟩))
  rw [reps_eq h]
  exact List.mem_ofFn.mpr ⟨i,by simp [e]⟩

theorem indexed_arrows (h : EncodesTest s T) (i j : Fin (size s)) :
    edge ((s,i.val),j.val) = true ↔ ((network T).relabel (index s)).Arrow i j := by
  rw [edge,decide_eq_true_eq,edge_iff h,Relations.arrow_relabel_iff]
  apply exists_congr
  intro u
  apply exists_congr
  intro v
  apply and_congr_right
  intro a
  rw [Fin.ext_iff,Fin.ext_iff,(ends h a).1,(ends h a).2]

theorem indexed_reference (h : EncodesTest s T) (i : Fin T.queries) :
    reference (s,i.val) =
      ((representatives T i).map (index s)).map Fin.val := by
  rw [reference,reps_eq h,List.getElem?_ofFn]
  simp only [i.isLt, dite_true, Option.join_some]
  cases e : representatives T i with
  | none => rfl
  | some v => simp [rep_index h e]

theorem indexed_sites (h : EncodesTest s T) (i : Fin (size s)) :
    site (s,i.val) = true ↔ i ∈ Repair.repSet T (Option.map (index s) ∘ representatives T) := by
  rw [site,decide_eq_true_eq,reps_eq h,List.mem_ofFn,Repair.repSet,mem_biUnion]
  apply exists_congr
  intro j
  simp only [mem_univ,true_and,Function.comp_apply,Option.mem_toFinset]
  cases e : representatives T j with
  | none => simp
  | some v => simp [Fin.ext_iff,rep_index h e]

/-- Only the vertices which occur on an arrow or as a query label must
be decoded. The unused indices may denote any vertex. -/
theorem indexed_recovery (h : EncodesTest s T) :
    ∃ g : Fin (size s) → Vertex T, (network T).Recovers (index s) g ∧
      ∀ v ∈ Repair.repSet T (representatives T), g (index s v) = v := by
  haveI : Nonempty (Vertex T) := ⟨.symbol ([],false)⟩
  let g (i : Fin (size s)) := Function.invFun (vertex (T := T)) i.val
  have back (v : Vertex T) (e : (index s v).val = vertex v) : g (index s v) = v := by
    unfold g
    rw [e]
    exact Function.leftInverse_invFun (vertex_injective T) v
  refine ⟨g,(network T).recovers_of_arrows _ _ (fun _ _ a =>
    ⟨back _ (ends h a).1,back _ (ends h a).2⟩),?_⟩
  intro v hv
  obtain ⟨i,_,e⟩ := mem_biUnion.mp hv
  exact back v (rep_index h (Option.mem_toFinset.mp e))

end Noncomputability.PermutationTest.Canonical.Raw
end

/- Noncomputability.IndexedStages -/
section
namespace Noncomputability.Layout.Ports
open Graph Control Sharing Switching ReferencePurity RealPauli Finset Nonadditivity Channels FlagEntropy
open Sampling.Pivot Sampling.Pivot.ReportDraw PermutationTest PermutationTest.Canonical
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096
set_option maxHeartbeats 7500000

theorem indexed_stages {L : PermutationTest} {s : TestCode} (desc : EncodesTest s L) :
    ∃ G : OfferGraph (Raw.size s) (Raw.size s),
      (∀ i j : Fin (Raw.size s), Raw.edge ((s,i.val),j.val) = true ↔ (i,j) ∈ G.H) ∧
      (∀ i : Fin (Raw.size s), Raw.site (s,i.val) = true ↔ i ∈ G.S) ∧
      GraphStages L G (Option.map (Raw.index s) ∘ Canonical.representatives L) := by
  let k := Raw.size s
  let f := Raw.index (T := L) s
  obtain ⟨g,recover,back⟩ := Raw.indexed_recovery desc
  have cycles := (network L).relabel_short f g recover (shortCycles L)
  have covers := (network L).relabel_covers f L (Canonical.generator L)
    (Canonical.representatives L) (Canonical.covers L)
  have agree {m : ℕ} (σ : Vertex L → Perm m) (d : ℕ) :=
    Repair.relabel_rejection L (Canonical.representatives L) f g back σ d
  let R := (Canonical.network L).relabel f
  let reps := Option.map f ∘ Canonical.representatives L
  let H : Finset (Fin k × Fin k) := univ.filter fun z => R.Arrow z.1 z.2
  have types (i j) : (i,j) ∈ H ↔ R.Arrow i j := by simp [H]
  let G : OfferGraph k k :=
    { H := H, S := Repair.repSet L reps
      apart := fun i _ e => cycles.loopless i ((types i i).mp e)
      outdeg := fun _ => (card_le_univ _).trans (Fintype.card_fin _).le
      indeg := fun _ => (card_le_univ _).trans (Fintype.card_fin _).le }
  refine ⟨G,fun i j => (Raw.indexed_arrows desc i j).trans (types i j).symm,
    Raw.indexed_sites desc,Nat.succ_pos _,rfl,(agree (m := 0) (fun _ => 1) 1).1,?_⟩
  intro b p even pos small adm
  have hp : p ∈ Set.Ioc (0:ℝ) (1/10) := ⟨pos,small.trans (by norm_num)⟩
  have unit : p ≤ 1 := hp.2.trans (by norm_num)
  intro F C valid J m σ pair triple
  have compat := (network L).relabel_defects f g recover σ
  obtain ⟨r,h,rel,edges,sites,perm,used⟩ := plans_with_loss G R cycles types even hp adm m (σ ∘ g)
    (compat.1.trans pair) (compat.2.trans triple)
  obtain ⟨up,hu⟩ := independent_law r.n (3/5) (by norm_num) (by norm_num)
  obtain ⟨act,ha⟩ := independent_law r.n p pos.le unit
  obtain ⟨nn,one⟩ := keep_valid r.n p ⟨pos.le,unit⟩
  have value := stage_value r G h used edges sites hp adm up act act hu ha ha
  have rejection (d) : Repair.pairRejection L reps r.σ d =
      Repair.pairRejection L (Canonical.representatives L) σ d := by
    rw [perm]
    exact (agree σ d).2
  obtain ⟨ρ,bell⟩ := provisional_bell_law r
  obtain ⟨read,matched,block⟩ := bell C
  refine ⟨r,h,up,act,nn,one,ρ,used,edges,sites,rejection,hu,ha,value,
    provisional_exists J valid r h up act act used hp adm,read,?_,?_,?_⟩
  · intro E measured
    rw [matched E measured, bell_rejection r L reps, rejection]
  · intro P
    exact block G h used edges sites hp adm up act act hu ha ha J P nn one
  intro P v hv ρ
  refine ⟨(C.branch_sampling valid r h used pos small adm up act act hu ha ha J P v hv).1,?_⟩
  intro E read ξ S replace
  rw [← value]
  exact C.branch_block valid r h used G edges sites pos small adm (f ∘ Canonical.generator L)
    reps (by rw [rel]; exact covers) sites up act act hu ha ha J P v hv E read
    (nn := nn) (one := one) replace

end Noncomputability.Layout.Ports
end

/- Noncomputability.RawProgram -/
section
namespace Noncomputability.PermutationTest.Canonical.Raw

open Primrec

variable {α β : Type} [Primcodable α] [Primcodable β]

private theorem singleton_rec {f : α → β} (hf : Primrec f) : Primrec fun x => [f x] :=
  list_cons.comp hf (const [])

private theorem base_rec : Primrec base :=
  Primrec.encode.comp ((const (none : Option (W × ℕ × Bool))).pair Primrec.id)

private theorem occ_rec {w : α → W} {a : α → Sym}
    (hw : Primrec w) (ha : Primrec a) (j : ℕ) :
    Primrec fun x => occ (w x) (a x) j :=
  Primrec.encode.comp ((option_some.comp (hw.pair ((const j).pair (const false)))).pair ha)

private theorem aux_rec {w : α → W} {a : α → Sym}
    (hw : Primrec w) (ha : Primrec a) (j : ℕ) :
    Primrec fun x => aux (w x) (a x) j :=
  Primrec.encode.comp ((option_some.comp (hw.pair ((const j).pair (const true)))).pair ha)

private theorem inverse_rec {w : α → W} {a b : α → Sym}
    (hw : Primrec w) (ha : Primrec a) (hb : Primrec b) :
    Primrec fun x => inverse (w x) (a x) (b x) := by
  have oa := occ_rec hw ha 0
  have ob := occ_rec hw hb 1
  have ua := aux_rec hw ha 0
  have ub := aux_rec hw hb 1
  refine Primrec.pair ?_ (const [])
  exact list_cons.comp (oa.pair ob) <|
    list_cons.comp (oa.pair ua) <|
    list_cons.comp (ua.pair (base_rec.comp ha)) <|
    list_cons.comp (ob.pair ub) <|
    singleton_rec (ub.pair (base_rec.comp hb))

private theorem triple_rec {w : α → W} {a b c : α → Sym}
    (hw : Primrec w) (ha : Primrec a) (hb : Primrec b) (hc : Primrec c) :
    Primrec fun x => triple (w x) (a x) (b x) (c x) := by
  have oa := occ_rec hw ha 2
  have ob := occ_rec hw hb 3
  have oc := occ_rec hw hc 4
  have ua := aux_rec hw ha 2
  have ub := aux_rec hw hb 3
  have uc := aux_rec hw hc 4
  refine Primrec.pair ?_ (singleton_rec (oa.pair (ob.pair oc)))
  exact list_cons.comp (oa.pair ua) <|
    list_cons.comp (ua.pair (base_rec.comp ha)) <|
    list_cons.comp (ob.pair ub) <|
    list_cons.comp (ub.pair (base_rec.comp hb)) <|
    list_cons.comp (oc.pair uc) <|
    singleton_rec (uc.pair (base_rec.comp hc))

private theorem join_rec {f g : α → Net} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun x => join (f x) (g x) :=
  (list_append.comp (fst.comp hf) (fst.comp hg)).pair
    (list_append.comp (snd.comp hf) (snd.comp hg))

private theorem product_rec {u w : α → W} (hu : Primrec u) (hw : Primrec w) :
    Primrec fun x => product (u x) (w x) := by
  have hk := list_append.comp hu hw
  exact join_rec
    (triple_rec hk (hu.pair (const false)) (hw.pair (const false)) (hk.pair (const true)))
    (inverse_rec hk (hk.pair (const false)) (hk.pair (const true)))

private theorem single_rec : Primrec single := by
  have h := singleton_rec (Primrec.id (α := Letter))
  exact Primrec.ite (Primrec.eq.comp snd (const true))
    (inverse_rec h ((singleton_rec (fst.pair (const false))).pair (const false))
      (h.pair (const false))) (const ([], []))

private def step (z : Letter × W × Net) : Net :=
  if z.2.1 = [] then single z.1 else
    join (single z.1) (join z.2.2 (product [z.1] z.2.1))

private theorem step_rec : Primrec step :=
  Primrec.ite (Primrec.eq.comp (fst.comp snd) (const [])) (single_rec.comp fst)
    (join_rec (single_rec.comp fst)
      (join_rec (snd.comp snd) (product_rec (singleton_rec fst) (fst.comp snd))))

private theorem mem_rec {l : α → List β} {a : α → β} (hl : Primrec l) (ha : Primrec a) :
    PrimrecPred fun x => a x ∈ l x :=
  (Primrec.eq.exists_mem_list.comp hl ha).of_eq (by simp)

theorem checks_rec : Primrec checks := by
  refine (list_rec (Primrec.id (α := W)) (const (([], []) : Net))
    (step_rec.comp snd).to₂).of_eq ?_
  intro w
  induction w with
  | nil => rfl
  | cons a w ih =>
    exact (congrArg (fun t => step (a, w, t)) ih).trans
      (by cases w <;> simp [step, checks])

theorem net_rec : Primrec net := by
  have h : Primrec (fun s : TestCode => s.2.1) := fst.comp snd
  exact (list_flatMap h (fst.comp (checks_rec.comp snd)).to₂).pair
    (list_flatMap h (snd.comp (checks_rec.comp snd)).to₂)

theorem reps_rec : Primrec reps := by
  exact list_map (fst.comp snd) <|
    (Primrec.ite (Primrec.eq.comp snd (const [])) (const none)
      (option_some.comp (base_rec.comp (snd.pair (const false))))).to₂

theorem arrows_rec : Primrec arrows := by
  have pairs : Primrec (fun e : ℕ × ℕ => [e, e.swap]) :=
    list_cons.comp Primrec.id (singleton_rec (snd.pair fst))
  have cycles : Primrec (fun t : ℕ × ℕ × ℕ =>
      [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)]) :=
    list_cons.comp (fst.pair (fst.comp snd)) <|
    list_cons.comp ((fst.comp snd).pair (snd.comp snd)) <|
    singleton_rec ((snd.comp snd).pair fst)
  exact list_append.comp (list_flatMap (fst.comp net_rec) (pairs.comp snd).to₂)
    (list_flatMap (snd.comp net_rec) (cycles.comp snd).to₂)

theorem labels_rec : Primrec labels := by
  exact list_append.comp
    (list_flatMap arrows_rec
      (list_cons.comp (fst.comp snd) (singleton_rec (snd.comp snd))).to₂)
    (listFilterMap reps_rec snd.to₂)

theorem size_rec : Primrec size := by
  exact succ.comp (list_foldr labels_rec (const 0)
    (nat_add.comp (fst.comp snd) (snd.comp snd)).to₂)

theorem edge_rec : Primrec edge := by
  exact (mem_rec (arrows_rec.comp (fst.comp fst)) ((snd.comp fst).pair snd)).decide

theorem site_rec : Primrec site := by
  exact (mem_rec (reps_rec.comp fst) (option_some.comp snd)).decide

theorem reference_rec : Primrec reference := by
  exact option_bind (list_getElem?.comp (reps_rec.comp fst) snd) snd.to₂

end Noncomputability.PermutationTest.Canonical.Raw
end

/- Noncomputability.LogApprox -/
section
/-! # Arbitrary precision by integer powers and binary ceilings -/

namespace Noncomputability
namespace LogCode

open Primrec in
theorem approx_rec : Primrec₂ approx := by
  exact (Sampling.clog_two_rec.comp
      (Binary.pow_rec.comp (succ.comp (fst.comp fst)) (succ.comp snd))).pair
      ((Sampling.clog_two_rec.comp
        (Binary.pow_rec.comp (succ.comp (fst.comp (snd.comp fst))) (succ.comp snd))).pair
      (nat_sub.comp (nat_mul.comp (succ.comp (snd.comp (snd.comp fst)))
        (succ.comp snd)) (const 1)))

private theorem log_pow (x : ℝ) (n : ℕ) :
    QIT.log2 (x^n) = n * QIT.log2 x := by
  rw [QIT.log2, QIT.log2, Real.log_pow, mul_div_assoc]

private theorem ceiling (m : ℕ) (hm : 0 < m) :
    QIT.log2 m ≤ Nat.clog 2 m ∧ (Nat.clog 2 m : ℝ) ≤ QIT.log2 m + 1 := by
  have lo : (m : ℝ) ≤ 2^Nat.clog 2 m := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) m
  have hi : (2 : ℝ)^Nat.clog 2 m ≤ m * 2 := by
    suffices h : 2^Nat.clog 2 m ≤ m * 2 by exact_mod_cast h
    cases h : Nat.clog 2 m with
    | zero => simp; omega
    | succ n =>
      rw [pow_succ]
      exact Nat.mul_le_mul_right 2 (Nat.pow_lt_of_lt_clog (by omega : n < Nat.clog 2 m)).le
  have a := QIT.log2_mono_of_pos (by exact_mod_cast hm) lo
  have b := QIT.log2_mono_of_pos (by positivity) hi
  rw [QIT.log2_mul (by positivity) (by norm_num)] at b
  simpa only [log_pow,QIT.log2_two,mul_one] using And.intro a b

private theorem rounded (a n : ℕ) :
    let ℓ := (n+1 : ℝ) * QIT.log2 (a+1 : ℝ)
    let t := (Nat.clog 2 ((a+1)^(n+1)) : ℝ)
    ℓ ≤ t ∧ t ≤ ℓ + 1 := by
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one, log_pow] using
    ceiling ((a+1)^(n+1)) (by positivity)

/-- One common exponent bounds the difference of the rounding errors
independently of the number and sizes of the original summands. -/
theorem approx_bound (c : LogCode) (n : ℕ) :
    |(approx c n).val - value c| ≤ 1 / ((n : ℝ) + 1) := by
  have prod : 1 ≤ (c.2.2+1)*(n+1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  rw [Fraction.val_eq]
  simp only [approx, ← Nat.cast_one (R := ℝ), ← Nat.cast_add, Nat.sub_add_cancel prod]
  simp only [value, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [show (QIT.log2 (c.1 + 1 : ℝ) - QIT.log2 (c.2.1 + 1 : ℝ)) / (c.2.2+1 : ℝ) =
    ((n+1 : ℝ) * QIT.log2 (c.1 + 1 : ℝ) - (n+1 : ℝ) * QIT.log2 (c.2.1 + 1 : ℝ)) /
      ((c.2.2+1 : ℝ) * (n+1 : ℝ)) by field_simp]
  rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < (c.2.2+1 : ℝ) * (n+1 : ℝ)), ← div_div]
  refine div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).mpr ?_) (by positivity)
  obtain ⟨lo,hi⟩ := rounded c.1 n
  obtain ⟨lo',hi'⟩ := rounded c.2.1 n
  exact abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) c.2.2],
    by linarith [Nat.cast_nonneg (α := ℝ) c.2.2]⟩

end LogCode

theorem LogNamed.effective {α : Type} [Primcodable α] {f : α → ℝ}
    (hf : LogNamed f) : Effective f := by
  obtain ⟨u,hu,eq⟩ := hf
  let g (x : α × ℕ) := LogCode.approx (u x.1) x.2
  refine ⟨fun x => (g x).val, ⟨g, LogCode.approx_rec.to_comp.comp
    (hu.comp Computable.fst) Computable.snd, fun _ => rfl⟩, ?_⟩
  intro x n
  rw [← eq x]
  exact LogCode.approx_bound (u x) n

end Noncomputability
end

/- Noncomputability.EffectiveThreshold -/
section
/-! # From exact logarithmic expressions to the capacity threshold -/

namespace Noncomputability
open Nat.Partrec Sampling Sampling.Pivot PermutationTest
set_option maxRecDepth 4096
set_option maxHeartbeats 3200000

theorem LogNamed.baseline {α : Type} [Primcodable α] {k b : α → ℕ} {p u F ξ : α → ℝ}
    (hk : Computable k) (pos : ∀ a, 0 < k a) (hb : Computable b)
    (hp : Named p) (hu : LogNamed u) (hF : LogNamed F)
    (hξ : Named ξ) (prob : ∀ a, ξ a ∈ Set.Icc (0:ℝ) 1) :
    LogNamed fun a => Sampling.Pivot.baseline (k a) (b a) (p a) (u a) (F a) (ξ a) := by
  have one : Named (fun _ : α => (1:ℝ)) := by simpa using Named.const (α := α) 1
  have a := hξ.xlog2 fun i => (prob i).1
  have b' := (one.sub hξ).xlog2 fun i => sub_nonneg.mpr (prob i).2
  have cost := ((Named.deletionMean hk pos hp).logNamed.add hF).weight (Named.nat hb)
  exact (hu.add (a.add b').neg).sub cost

theorem ReadoutFamily.named_slack (d : ReadoutFamily) (T : Code → PermutationTest)
    (hk : Computable d.k) (hΔ : Computable d.Δ)
    (hc : Computable fun c => (Repair.repSet (T c) (Canonical.representatives (T c))).card) :
    Named fun c => d.slack c (T c) := by
  have one : Named (fun _ : Code => (1:ℝ)) := by simpa using Named.const (α := Code) 1
  have two : Named (fun _ : Code => (2:ℝ)) := by simpa using Named.const (α := Code) 2
  have pow : Named (fun c => (d.Δ c : ℝ)^4) := by
    simpa only [Nat.cast_pow] using
      (Named.nat (Binary.pow_rec.to_comp.comp hΔ (Computable.const 4)))
  exact ((((two.mul (Named.nat hk)).mul pow).add one).add (Named.nat hc))

/-- Arbitrary precision suffices in particular for the one-bit estimate in
the register reduction. No spectral approximation oracle is assumed. -/
theorem ReadoutFamily.effective_threshold (d : ReadoutFamily) (T : Code → PermutationTest)
    (hk : Computable d.k) (hΔ : Computable d.Δ) (hx : Computable d.x)
    (hc : Computable fun c => (Repair.repSet (T c) (Canonical.representatives (T c))).card)
    {D : Stage → ℕ} (hD : Computable D) (rate : ∀ i, d.ξ i = replacementRate (D i))
    (hu : LogNamed d.u) (hF : LogNamed d.F) :
    Effective (d.threshold T) := by
  have hb : Computable d.b :=
    Primrec.nat_mul.to_comp.comp (Computable.const 2)
      (Binary.pow_rec.to_comp.comp hx (Computable.const 40))
  have hp : Named d.p := Named.invNat hx d.scale
  have hξ : Named d.ξ := by
    rw [funext rate]
    exact Named.replacementRate hD
  have prob (i) : d.ξ i ∈ Set.Icc (0:ℝ) 1 := by
    obtain ⟨_,pos,unit,_⟩ := replacement_parameters (d.x i) (D i) (d.scale i)
    rw [rate i]
    exact ⟨pos.le,unit⟩
  have hB : LogNamed d.B := LogNamed.baseline (hk.comp Computable.fst)
    (fun i => d.types i.1) hb hp hu hF hξ prob
  have slack := (d.named_slack T hk hΔ hc).comp (Computable.fst (β := ℕ))
  exact (hB.add slack.logNamed).effective

end Noncomputability
end

/- Noncomputability.HashBits -/
section
/-! # Numbering, evaluating and counting the surjective binary hashes -/

namespace Noncomputability
open Sharing Switching
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1800000

open Layout Primrec

private def hashRow (b t : ℕ) (x : Word b) : Word (b/2) :=
  (Binary.wordEquiv (b/2)).symm
    (Fin.ofNat _ (Binary.row (b/2) t (Binary.wordEquiv b x)))

private theorem hashRow_rec {α : Type} [Primcodable α] {b t : α → ℕ}
    (hb : Primrec b) (ht : Primrec t) {x : ∀ a, Word (b a)} (hx : WRec x) :
    WRec fun a => hashRow (b a) (t a) (x a) := by
  let half := nat_div.comp hb (const 2)
  unfold WRec
  refine (nat_mod.comp (Binary.row_rec half ht hx)
    (Binary.pow_rec.comp (const 2) half)).of_eq fun a => ?_
  simp only [hashRow, Equiv.apply_symm_apply, Fin.val_ofNat]

private def fullTable (b t : ℕ) : Prop :=
  (∀ x y, hashRow b t (x+y) = hashRow b t x + hashRow b t y) ∧
    Function.Surjective (hashRow b t)

private theorem fullTable_rec : PrimrecPred fun z : ℕ × ℕ => fullTable z.1 z.2 := by
  have add : PrimrecPred fun z : ℕ × ℕ => ∀ x y,
      hashRow z.1 z.2 (x+y) = hashRow z.1 z.2 x + hashRow z.1 z.2 y := by
    apply word_all_rec fst
    intro β _ s hs x hx
    apply word_all_rec (fst.comp hs)
    intro γ _ t ht y hy
    have hb := fst.comp (hs.comp ht)
    have hu := snd.comp (hs.comp ht)
    exact (hashRow_rec hb hu ((hx.comp ht).add hy hb)).eq
      ((hashRow_rec hb hu (hx.comp ht)).add (hashRow_rec hb hu hy) (nat_div.comp hb (const 2)))
  have onto : PrimrecPred fun z : ℕ × ℕ =>
      ∀ y : Word (z.1/2), ¬∀ x, ¬hashRow z.1 z.2 x = y := by
    apply word_all_rec (nat_div.comp fst (const 2))
    intro β _ s hs y hy
    apply PrimrecPred.not
    apply word_all_rec (fst.comp hs)
    intro γ _ t ht x hx
    exact ((hashRow_rec (fst.comp (hs.comp ht)) (snd.comp (hs.comp ht)) hx).eq (hy.comp ht)).not
  exact add.and (onto.of_eq fun z => by simp [Function.Surjective])

private theorem hashRow_value (b : ℕ) (t : Fin (2^((b/2)*2^b))) (i : Fin (2^b)) :
    hashRow b t.val ((Binary.wordEquiv b).symm i) =
      (Binary.rowsEquiv (b/2) (2^b)).symm t i := by
  obtain ⟨z,rfl⟩ := (Binary.rowsEquiv (b/2) (2^b)).surjective t
  simp [hashRow, Fin.ofNat_eq_cast]

private def hashTable (b : ℕ) (t : {t : Fin (2^((b/2)*2^b)) // fullTable b t.val}) :
    Hash b :=
  ⟨(AddMonoidHom.mk' (hashRow b t.val.val) t.property.1).toZModLinearMap 2,t.property.2⟩

private noncomputable def hashTableEquiv (b : ℕ) :
    {t : Fin (2^((b/2)*2^b)) // fullTable b t.val} ≃ Hash b := by
  refine Equiv.ofBijective (hashTable b) ⟨?_, ?_⟩
  · intro t u eq
    apply Subtype.ext
    apply (Binary.rowsEquiv (b/2) (2^b)).symm.injective
    funext i
    rw [← hashRow_value, ← hashRow_value]
    exact congrArg (fun h : Hash b => h.map ((Binary.wordEquiv b).symm i)) eq
  · intro h
    let t := Binary.rowsEquiv (b/2) (2^b) (fun i => h.val ((Binary.wordEquiv b).symm i))
    have eq : hashRow b t.val = h.val := by
      funext x
      obtain ⟨i,rfl⟩ := (Binary.wordEquiv b).symm.surjective x
      rw [hashRow_value]
      simp only [t, Equiv.symm_apply_apply]
    have ok : fullTable b t.val := by
      unfold fullTable
      rw [eq]
      exact ⟨map_add h.val,h.property⟩
    exact ⟨⟨t,ok⟩,Subtype.ext (LinearMap.ext (congrFun eq))⟩

/-- A single program evaluates the numbered hash on a numbered word. -/
theorem Switching.hash_index :
    Primrec (fun b => Fintype.card (Hash b)) ∧
      ∃ (E : ∀ b, Hash b ≃ Fin (Fintype.card (Hash b))) (u : ℕ × ℕ × ℕ → ℕ),
        Primrec u ∧ ∀ b (h : Hash b) (x : Word b),
          u (b,(E b h).val,(Binary.wordEquiv b x).val) =
            (Binary.wordEquiv (b/2) (h.map x)).val := by
  have bound : Primrec (fun b : ℕ => 2^((b/2)*2^b)) :=
    Binary.pow_rec.comp (const 2)
      (nat_mul.comp (nat_div.comp .id (const 2)) (Binary.pow_rec.comp (const 2) .id))
  obtain ⟨size,E,v,hv,hv'⟩ := rank_equiv bound fullTable fullTable_rec hashTableEquiv
  let u (z : ℕ × ℕ × ℕ) := Binary.row (z.1/2) (v (z.1,z.2.1)) z.2.2 % 2^(z.1/2)
  have half : Primrec (fun z : ℕ × ℕ × ℕ => z.1/2) := nat_div.comp fst (const 2)
  refine ⟨size,E,u,nat_mod.comp
      (Binary.row_rec half (hv.comp (fst.pair (fst.comp snd))) (snd.comp snd))
      (Binary.pow_rec.comp (const 2) half), ?_⟩
  intro b h x
  have read (t) : hashRow b ((hashTableEquiv b).symm t).val.val x = t.map x := by
    exact congrArg (fun g : Hash b => g.map x) ((hashTableEquiv b).apply_symm_apply t)
  unfold u
  rw [hv', Equiv.symm_apply_apply, ← read]
  simp only [hashRow, Equiv.apply_symm_apply, Fin.val_ofNat]

theorem Switching.hashCard_rec : Primrec (fun b => Fintype.card (Hash b)) := by
  exact hash_index.1

theorem LogNamed.hashBits {α : Type} [Primcodable α] {b : α → ℕ} (hb : Computable b) :
    LogNamed fun a => Control.bits (fun _ : Hash (b a) => (Fintype.card (Hash (b a)) : ℝ)⁻¹) := by
  have size := hashCard_rec.to_comp.comp hb
  have pos (a : α) : 1 ≤ Fintype.card (Hash (b a)) :=
    Fintype.card_pos_iff.mpr (hash_nonempty _)
  have weight := (Named.invNat size pos).comp (Computable.fst (β := ℕ))
  exact LogNamed.codedBits (I := fun a => Hash (b a))
    (p := fun a _ => (Fintype.card (Hash (b a)) : ℝ)⁻¹) size weight
    (fun _ => ⟨(Fintype.equivFin _).symm, fun _ => rfl⟩)
    (fun _ _ => by positivity)

end Noncomputability
end

/- Noncomputability.FactorTape -/
section
/-! # Entropy of the independent choices on a single tape -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Survival Sharing Switching Nomination BellDraw Finset
open scoped Classical
set_option synthInstance.maxSize 32768
set_option maxRecDepth 4096

private theorem total_pair {X Y : Type} [Fintype X] [Fintype Y] {p : X → ℝ} {q : Y → ℝ}
    (hp : ∑ x, p x = 1) (hq : ∑ y, q y = 1) :
    (∑ z : X × Y, p z.1 * q z.2) = 1 := by
  simp only [Fintype.sum_prod_type, ← mul_sum, hq, mul_one, hp]

theorem seed_bits {k : ℕ} (b : ℕ) (θ a u t d : ℝ) (π : Fin k → ℝ) :
    bits (seedMass θ a u t d π : Seed b k → ℝ) =
      bits (BellDraw.modeMass θ a u) +
      bits (fun _ : Hash b => (Fintype.card (Hash b) : ℝ)⁻¹) +
      bits (fun z : Bool => if z then t else 1-t) +
      bits (proposal (eligibleRate a t d) π) := by
  let _ := hash_nonempty b
  let m := BellDraw.modeMass θ a u
  let h := fun _ : Hash b => (Fintype.card (Hash b) : ℝ)⁻¹
  let r := fun z : Bool => if z then t else 1-t
  let v := proposal (eligibleRate a t d) π
  have hm : ∑ x, m x = 1 := by
    simp only [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_bool,
      Fintype.sum_unique, m, BellDraw.modeMass]
    ring
  have hh : ∑ x, h x = 1 := by simp [h, Fintype.card_ne_zero]
  have hr : ∑ x, r x = 1 := by simp [r]
  have hv : ∑ x, v x = 1 := by
    rw [Fintype.sum_option]
    simp only [v, proposal, ← sum_div]
    ring
  have factors : (seedMass θ a u t d π : Seed b k → ℝ) = fun s =>
      m s.1 * (h s.2.1 * (r s.2.2.1 * v s.2.2.2)) := by
    funext s
    simp only [seedMass, m, h, r, v, mul_assoc]
  rw [factors, product_bits _ _ hm (total_pair hh (total_pair hr hv)),
    product_bits _ _ hh (total_pair hr hv), product_bits _ _ hr hv,
    add_assoc, add_assoc]

theorem one_use_bits {k Δ : ℕ} (b : ℕ) (g : OfferGraph k Δ) (p : ℝ) :
    bits (oneUse g p : LocalTape b k → ℝ) =
      (∑ i : Fin k, bits (seedMass (4/5) (rawRate p) (rawRate p) (typeShare i)
        (p^3) (g.rate (p^5) i) : Seed b k → ℝ)) +
      (∑ i : Fin k, bits (seedMass 0 p 0 (typeShare i)
        (p^3) (fun j => g.rate (p^5) j i) : Seed b k → ℝ)) +
      ∑ i : Fin k, bits (checkBit g.S (checkBias p) i) := by
  let x (i : Fin k) : Seed b k → ℝ :=
    seedMass (4/5) (rawRate p) (rawRate p) (typeShare i) (p^3) (g.rate (p^5) i)
  let y (i : Fin k) : Seed b k → ℝ :=
    seedMass 0 p 0 (typeShare i) (p^3) (fun j => g.rate (p^5) j i)
  let c := checkBit g.S (checkBias p)
  have hx : ∀ i, ∑ z, x i z = 1 := fun i => seed_total b _ _ _ _ _ _
  have hy : ∀ i, ∑ z, y i z = 1 := fun i => seed_total b _ _ _ _ _ _
  have hc : ∀ i, ∑ z, c i z = 1 := fun i => by simp [c, checkBit]
  change bits (fun z : LocalTape b k => (∏ i, x i (z.1 i)) *
    ((∏ i, y i (z.2.1 i)) * ∏ i, c i (z.2.2 i))) = _
  rw [product_bits _ _ (product_mass x hx) (total_pair (product_mass y hy) (product_mass c hc)),
    product_bits _ _ (product_mass y hy) (product_mass c hc),
    indexed_bits x hx, indexed_bits y hy, indexed_bits c hc, add_assoc]

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.EffectiveSeed -/
section
/-! # Effective seed and survival entropies with variable alphabet size -/

namespace Noncomputability
open Control Sampling.Pivot.BellDraw Sampling.Pivot.ReportDraw Switching

variable {α : Type} [Primcodable α] {n b : α → ℕ}
  {θ a u t d : α → ℝ} {w : α × ℕ → ℝ}

theorem LogNamed.seedBits (hn : Computable n) (hb : Computable b)
    (hθ : Named θ) (ha : Named a) (hu : Named u) (ht : Named t)
    (hd : Named d) (hw : Named w) :
    LogNamed fun x => Control.bits (seedMass (θ x) (a x) (u x) (t x) (d x)
      (fun i : Fin (n x) => w (x,i.val)) : Seed (b x) (n x) → ℝ) := by
  have one : Named (fun _ : α => (1:ℝ)) := by simpa using Named.const (α := α) 1
  have mode : LogNamed fun x => Control.bits (modeMass (θ x) (a x) (u x)) := by
    apply LogNamed.signedBits
    rintro ((_ | (_ | _)) | ⟨⟩)
    · exact ((one.sub hθ).sub ha).sub hu
    · exact hu
    · exact ha
    · exact hθ
  have mark : LogNamed fun x => Control.bits (fun z : Bool => if z then t x else 1-t x) := by
    apply LogNamed.signedBits
    rintro (_ | _)
    · exact one.sub ht
    · exact ht
  have rate : Named fun x => eligibleRate (a x) (t x) (d x) := ha.mul (one.sub (ht.mul hd))
  simp_rw [seed_bits]
  exact ((mode.add (LogNamed.hashBits hb)).add mark).add (LogNamed.proposalBits hn rate hw)

theorem LogNamed.keepBits (hn : Computable n) {p : α → ℝ} (hp : Named p) :
    LogNamed fun x => Control.bits (keepMass (p x) : Keeps (n x) → ℝ) := by
  have one : Named (fun _ : α => (1:ℝ)) := by simpa using Named.const (α := α) 1
  have two : Named (fun _ : α => (2:ℝ)) := by simpa using Named.const (α := α) 2
  have single : LogNamed fun x => Control.bits (survival (p x ^ 3)) := by
    apply LogNamed.signedBits
    rintro (_ | _)
    · exact hp.pow 3
    · exact one.sub (hp.pow 3)
  simp_rw [keep_bits]
  exact single.weight (two.mul (Named.nat hn))

end Noncomputability
end

/- Noncomputability.OfferRates -/
section
/-! # Rational programs for nominations, checks and type shares -/

namespace Noncomputability
open Control Sampling.Pivot

variable {α : Type} [Primcodable α] {k Δ : α → ℕ}

theorem Named.offerRates (g : ∀ x, OfferGraph (k x) (Δ x))
    {edge : (α × ℕ) × ℕ → Bool} {site : α × ℕ → Bool}
    (he : Computable edge) (hs : Computable site)
    (edges : ∀ x (i j : Fin (k x)), edge ((x,i.val),j.val) = true ↔ (i,j) ∈ (g x).H)
    (sites : ∀ x (i : Fin (k x)), site (x,i.val) = true ↔ i ∈ (g x).S)
    {p : α → ℝ} (hp : Named p) :
    ∃ w : (α × ℕ) × ℕ → ℝ, Named w ∧ ∀ x (i j : Fin (k x)),
      w ((x,i.val),j.val) = (g x).rate (p x ^ 5) i j := by
  have same : Computable (fun z : (α × ℕ) × ℕ => decide (z.1.2 = z.2)) :=
    (Primrec.eq.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).decide.to_comp
  have zero : Named (fun _ : (α × ℕ) × ℕ => (0 : ℝ)) := by
    simpa using (Named.const (α := (α × ℕ) × ℕ) 0)
  have q := (hp.pow 5).comp ((Computable.fst (β := ℕ)).comp (Computable.fst (β := ℕ)))
  have check := Named.cond (hs.comp Computable.fst) (q.pow 3) zero
  refine ⟨_, Named.cond he q (Named.cond same check zero), ?_⟩
  intro x i j
  by_cases eq : i = j <;>
    simp [OfferGraph.rate, edges, sites, Fin.val_inj, eq]

theorem Named.checkRates (g : ∀ x, OfferGraph (k x) (Δ x))
    {site : α × ℕ → Bool} (hs : Computable site)
    (sites : ∀ x (i : Fin (k x)), site (x,i.val) = true ↔ i ∈ (g x).S)
    {p : α → ℝ} (hp : Named p) (hk : Computable k) :
    ∃ f : α × ℕ → ℝ, Named f ∧ ∀ x (i : Fin (k x)),
      f (x,i.val) = if i ∈ (g x).S then ReportDraw.checkBias (p x) i else 0 := by
  have zero : Named (fun _ : α × ℕ => (0 : ℝ)) := by simpa using (Named.const (α := α × ℕ) 0)
  have one : Named (fun _ : α × ℕ => (1 : ℝ)) := by simpa using (Named.const (α := α × ℕ) 1)
  have two : Named (fun _ : α × ℕ => (2 : ℝ)) := by simpa using (Named.const (α := α × ℕ) 2)
  have base : Named (fun _ : α × ℕ => (4 : ℝ)/5) := by
    simpa using (Named.ratConst (α := α × ℕ) (4/5))
  have rate := hp.comp (Computable.fst (β := ℕ))
  have raw := rate.rawRate
  have initial := (base.add raw).add (raw.div two)
  have δ := ((rate.pow 3).mul ((Named.nat Computable.snd).add one)).div
    (Named.nat (hk.comp Computable.fst))
  have first := initial.sub (raw.mul δ)
  have second := rate.mul (one.sub δ)
  refine ⟨_, Named.cond hs ((one.sub first).sub second) zero, ?_⟩
  intro x i
  simp only [sites, ReportDraw.checkBias, Repair.firstWidth, Repair.secondWidth, Repair.rate]

theorem Named.typeShare (hk : Computable k) :
    ∃ f : α × ℕ → ℝ, Named f ∧ ∀ x (i : Fin (k x)),
      f (x,i.val) = Sampling.typeShare i := by
  have one : Named (fun _ : α × ℕ => (1 : ℝ)) := by simpa using (Named.const (α := α × ℕ) 1)
  exact ⟨_, ((Named.nat Computable.snd).add one).div (Named.nat (hk.comp Computable.fst)),
    fun _ _ => rfl⟩

end Noncomputability
end

/- Noncomputability.DrawLossWidth -/
section
/-! # Width independence of the hidden report entropy -/

namespace Noncomputability.Sampling.Pivot.ReportDraw
open Control Graph Switching BellDraw Finset
open scoped Classical

private theorem keep_independent {X Y H Z : Type}
    [Fintype X] [Fintype Y] [DecidableEq Y] [Fintype H] [DecidableEq H] [Fintype Z]
    (μ : X → ℝ) (ν : H → ℝ) (f : X → Y) (w : Z → ℝ) (g : Z → Y × H)
    (e : X × H ≃ Z) (mass : ∀ z, w (e z) = μ z.1 * ν z.2)
    (report : ∀ z, g (e z) = (f z.1,z.2)) (hm : ∑ x, μ x = 1) (hn : ∑ h, ν h = 1) :
    bits w - bits (law w g) = bits μ - bits (law μ f) := by
  have hf : ∑ y, law μ f y = 1 := by
    unfold law
    rw [sum_comm]
    simpa using hm
  have joint : bits w = bits μ + bits ν := by
    rw [← product_bits μ ν hm hn]
    unfold bits
    rw [← e.sum_comp (fun z => QIT.xlog2 (w z))]
    simp only [mass]
  have observed : law w g = fun y => law μ f y.1 * ν y.2 := by
    funext ⟨y,h⟩
    unfold law
    rw [← e.sum_comp (fun z => if g z = (y,h) then w z else 0),
      Fintype.sum_prod_type, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    by_cases he : f x = y <;> simp [report, mass, he]
  rw [joint, observed, product_bits (law μ f) ν hf hn, add_sub_add_right_eq_sub]

private abbrev Choices := (Finset Graph.Site × Bool × Bool) × Bool × Bool

private def insertHash (b : ℕ) : Choices × Hash b ≃ PortTrial b where
  toFun z := ((z.1.1.1,z.1.1.2.1,z.1.1.2.2,z.2),z.1.2)
  invFun u := (((u.1.1,u.1.2.1,u.1.2.2.1),u.2),u.1.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The independent hash is part of the report, so discarding the other
choices costs the same entropy at every width. -/
theorem draw_loss_width (b : ℕ) (p : ℝ) : drawLoss b p = drawLoss 0 p := by
  let μ (z : Choices) :=
    (if z.1.2.1 then (3:ℝ)/5 else 1-3/5) / Fintype.card (Finset Graph.Site) /
      2 * ((if z.2.1 then p else 1-p) * (if z.2.2 then p else 1-p))
  let f (z : Choices) := (portTrialReport (insertHash 0 (z,(hash_nonempty 0).some))).1
  have hm : ∑ z, μ z = 1 := by
    simp only [μ, Fintype.sum_prod_type, Fintype.sum_bool, Bool.false_eq_true,
      if_true, if_false, sum_const, card_univ, nsmul_eq_mul]
    field_simp
    ring
  have loss (k : ℕ) : drawLoss k p = bits μ - bits (law μ f) := by
    let _ := hash_nonempty k
    let ν := fun _ : Hash k => (Fintype.card (Hash k) : ℝ)⁻¹
    refine keep_independent μ ν f (portTrialMass p) portTrialReport (insertHash k)
      ?_ (fun _ => rfl) hm ?_
    · intro z
      simp only [portTrialMass, insertHash, Equiv.coe_fn_mk, μ, ν, div_eq_mul_inv]
      exact mul_right_comm _ _ _
    · simp [ν, Fintype.card_ne_zero]
  exact (loss b).trans (loss 0).symm

end Noncomputability.Sampling.Pivot.ReportDraw
end

/- Noncomputability.DrawLossEffective -/
section
/-! # Effective entropy loss without computing the hash width -/

namespace Noncomputability

variable {α : Type} [Primcodable α]

theorem Named.fintypeSum {I : Type} [Fintype I] {p : α → I → ℝ}
    (hp : ∀ i, Named fun a => p a i) :
    Named fun a => ∑ i, p a i := by
  classical
  suffices h : ∀ s : Finset I, Named fun a => ∑ i ∈ s, p a i from h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty, Nat.cast_zero] using Named.const (α := α) 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hp i).add ih

theorem Named.law {I Y : Type} [Fintype I] [DecidableEq Y] {p : α → I → ℝ}
    (hp : ∀ i, Named fun a => p a i) (f : I → Y) (y : Y) :
    Named fun a => Control.law (p a) f y := by
  refine Named.fintypeSum (p := fun a i => if f i = y then p a i else 0) fun i => ?_
  by_cases h : f i = y
  · simpa only [if_pos h] using hp i
  · simpa only [if_neg h, Nat.cast_zero] using Named.const (α := α) 0

theorem LogNamed.lawBits {I Y : Type} [Fintype I] [Fintype Y] [DecidableEq Y]
    {p : α → I → ℝ} (hp : ∀ i, Named fun a => p a i)
    (pos : ∀ a i, 0 ≤ p a i) (f : I → Y) :
    LogNamed fun a => Control.bits (Control.law (p a) f) := by
  refine LogNamed.bits (p := fun a => Control.law (p a) f) (Named.law hp f) ?_
  exact fun a _ => Finset.sum_nonneg fun i _ => ite_nonneg (pos a i) le_rfl

open Sampling.Pivot.ReportDraw Switching

private theorem trial_named {p : α → ℝ} (hp : Named p) (z : PortTrial 0) :
    Named fun a => portTrialMass (p a) z := by
  let _ := hash_nonempty 0
  have one : Named (fun _ : α => (1:ℝ)) := by simpa using Named.const (α := α) 1
  have up : Named (fun _ : α => (3:ℝ)/5) := by
    simpa using (Named.const (α := α) 3).divNat (Computable.const 5) (fun _ => by decide)
  have raw : Named (fun _ : α => if z.1.2.1 then (3:ℝ)/5 else 1-3/5) := by
    cases z.1.2.1
    · exact one.sub up
    · exact up
  have coin (x : Bool) : Named fun a => if x then p a else 1-p a := by
    cases x
    · exact one.sub hp
    · exact hp
  have base := raw.divNat (Computable.const (Fintype.card (Finset Graph.Site)))
    (fun _ => Fintype.card_pos)
  have fair := base.divNat (Computable.const 2) (fun _ => by decide)
  have init := fair.divNat (Computable.const (Fintype.card (Hash 0))) (fun _ => Fintype.card_pos)
  simpa only [portTrialMass, Nat.cast_ofNat] using init.mul ((coin z.2.1).mul (coin z.2.2))

theorem LogNamed.drawLoss {p : α → ℝ} (hp : Named p)
    (pos : ∀ a, p a ∈ Set.Icc (0:ℝ) 1) (b : α → ℕ) :
    LogNamed fun a => Sampling.Pivot.ReportDraw.drawLoss (b a) (p a) := by
  classical
  let μ (a : α) : PortTrial 0 → ℝ := portTrialMass (p a)
  have named : ∀ z, Named fun a => μ a z := trial_named hp
  have nn (a : α) (z : PortTrial 0) : 0 ≤ μ a z := by
    have coin (x : Bool) : 0 ≤ if x then p a else 1-p a :=
      ite_nonneg (pos a).1 (sub_nonneg.mpr (pos a).2)
    have up : 0 ≤ if z.1.2.1 then (3:ℝ)/5 else 1-3/5 := by split <;> norm_num
    exact mul_nonneg (div_nonneg (div_nonneg (div_nonneg up (by positivity))
      (by positivity)) (by positivity)) (mul_nonneg (coin _) (coin _))
  rw [show (fun a => Sampling.Pivot.ReportDraw.drawLoss (b a) (p a)) =
    (fun a => Sampling.Pivot.ReportDraw.drawLoss 0 (p a)) from
      funext fun a => draw_loss_width (b a) (p a)]
  exact (LogNamed.bits (p := μ) named nn).sub (LogNamed.lawBits (p := μ) named nn portTrialReport)

end Noncomputability
end


