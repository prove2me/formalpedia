-- Prove2me | Definitions.hex_31.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RttUpperRelationsFromDescent
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_RttUpperRelationsFromDescent
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T03:24:34.622994+00:00
-- url     : https://prove2.me/theorems/31dd9944-3c11-4339-9098-1bc536da7640
-- title:
--   Rtt Upper Relations From Descent
-- statement:
--   Definitions and structural lemmas for Rtt Upper Relations From Descent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RttUpperRelationsFromDescent.lean

import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_33.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CmHalfIntegralGeneratorMemAlgebraicClosure
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res


set_option autoImplicit false
open Matrix Formalism.YangianSpanCharacter.T
noncomputable section
namespace Formalism.FourierDecayAlt.P.Qx7
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section Qdet
variable {A : Type} [Ring A] [Algebra ℂ A]
end Qdet
section Mono
def logD (A B c : ℂ) : ℂ →L[ℝ] ℂ :=
  (A / c) • (ContinuousLinearMap.id ℝ ℂ) + (B / star c) • (Complex.conjCLE : ℂ →L[ℝ] ℂ)
theorem logD_apply (A B c h : ℂ) : logD A B c h = A / c * h + B / star c * star h := by
  simp [logD]
def LD (f : ℂ → ℂ) (c A B : ℂ) : Prop := HasFDerivAt f (f c • logD A B c) c
theorem LD.star {f : ℂ → ℂ} {c A B : ℂ} (hf : LD f c A B) :
    LD (fun x => star (f x)) c (star B) (star A) := by
  have h := (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp c hf
  refine h.congr_fderiv (ContinuousLinearMap.ext fun x => ?_)
  simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, logD_apply, smul_eq_mul,
    ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_mul, map_add, map_div₀, Complex.star_def,
    Complex.conj_conj]
  ring
def mu (β : ℂ) (n : ℤ) (s s' : ℕ) (c : ℂ) : ℂ :=
  ((‖c‖ : ℝ) : ℂ) ^ (2 * β) * c ^ n * (c ^ s)⁻¹ * (star c ^ s')⁻¹
end Mono
section Rep
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
structure Term (k r : ℕ) (E : Type*) where
  co : ℂ
  s : ℕ
  s' : ℕ
  Ψ : Mx k r → E
def ev (β : ℂ) (n : ℤ) (l : Fin r) (L : List (Term k r E)) (c : Fin r → ℂ) (g : Mx k r) : E :=
  (L.map fun t => (t.co * mu β n t.s t.s' (c l)) • t.Ψ g).sum
variable (β : ℂ) (n : ℤ) (l : Fin r)
@[simp] theorem ev_nil (c : Fin r → ℂ) (g : Mx k r) : ev β n l ([] : List (Term k r E)) c g = 0 := rfl
@[simp] theorem ev_cons (t : Term k r E) (L : List (Term k r E)) (c : Fin r → ℂ) (g : Mx k r) :
    ev β n l (t :: L) c g = (t.co * mu β n t.s t.s' (c l)) • t.Ψ g + ev β n l L c g := by
  simp [ev]
@[simp] theorem ev_append (L L' : List (Term k r E)) (c : Fin r → ℂ) (g : Mx k r) :
    ev β n l (L ++ L') c g = ev β n l L c g + ev β n l L' c g := by
  simp [ev]
def WD (l : Fin r) (F : (Fin r → ℂ) → E) (c : Fin r → ℂ) (P Pb : E) : Prop :=
  ∃ F' : (Fin r → ℂ) →L[ℝ] E, HasFDerivAt F F' c ∧
    c l • ((1 / 2 : ℂ) • (F' (Pi.single l 1) - Complex.I • F' (Pi.single l Complex.I))) = P ∧
    star (c l) • ((1 / 2 : ℂ) • (F' (Pi.single l 1) + Complex.I • F' (Pi.single l Complex.I))) = Pb
theorem WD.pOp {F : (Fin r → ℂ) → E} {c : Fin r → ℂ} {P Pb : E} (h : WD l F c P Pb) (hc : c ∈ OmX r) :
    pOp l F c = P ∧ pbOp l F c = Pb := by
  obtain ⟨F', hF, h1, h2⟩ := h
  constructor
  · simp only [Formalism.QuantumDeterminants.pOp, if_pos hc, wirt, hF.fderiv, h1]
  · simp only [Formalism.QuantumDeterminants.pbOp, if_pos hc, wirtBar, hF.fderiv, h2]
def sc (κ : ℕ → ℕ → ℂ) (L : List (Term k r E)) : List (Term k r E) :=
  L.map fun t => { t with co := κ t.s t.s' * t.co }
end Rep
section Rep2
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable (β : ℂ) (n : ℤ) (l : Fin r)
def Rep (G : Set (Mx k r)) (Φ : Fn k r E) (L : List (Term k r E)) : Prop :=
  ∀ c ∈ OmX r, ∀ g ∈ G, Φ c g = ev β n l L c g
def shS (L : List (Term k r E)) : List (Term k r E) := L.map fun t => { t with s := t.s + 1 }
def shS' (L : List (Term k r E)) : List (Term k r E) := L.map fun t => { t with s' := t.s' + 1 }
def opQ (T : (Mx k r → E) → Mx k r → E) (L : List (Term k r E)) : List (Term k r E) :=
  L.map fun t => { t with Ψ := T t.Ψ }
def AllP (P : (Mx k r → E) → Prop) (L : List (Term k r E)) : Prop := ∀ t ∈ L, P t.Ψ
theorem AllP.sc {P : (Mx k r → E) → Prop} {L : List (Term k r E)} (h : AllP P L) (κ : ℕ → ℕ → ℂ) :
    AllP P (sc κ L) := by
  intro t ht
  simp only [Qx7.sc, List.mem_map] at ht
  obtain ⟨t', ht', rfl⟩ := ht
  exact h t' ht'
theorem AllP.shS {P : (Mx k r → E) → Prop} {L : List (Term k r E)} (h : AllP P L) : AllP P (shS L) := by
  intro t ht
  simp only [Qx7.shS, List.mem_map] at ht
  obtain ⟨t', ht', rfl⟩ := ht
  exact h t' ht'
theorem AllP.shS' {P : (Mx k r → E) → Prop} {L : List (Term k r E)} (h : AllP P L) : AllP P (shS' L) := by
  intro t ht
  simp only [Qx7.shS', List.mem_map] at ht
  obtain ⟨t', ht', rfl⟩ := ht
  exact h t' ht'
theorem AllP.opQ {P : (Mx k r → E) → Prop} {L : List (Term k r E)} (h : AllP P L)
    {T : (Mx k r → E) → Mx k r → E} (hT : ∀ f, P f → P (T f)) : AllP P (opQ T L) := by
  intro t ht
  simp only [Qx7.opQ, List.mem_map] at ht
  obtain ⟨t', ht', rfl⟩ := ht
  exact hT _ (h t' ht')
theorem AllP.append {P : (Mx k r → E) → Prop} {L L' : List (Term k r E)} (h : AllP P L) (h' : AllP P L') :
    AllP P (L ++ L') := by
  intro t ht
  rcases List.mem_append.1 ht with h1 | h1
  · exact h t h1
  · exact h' t h1
variable {β n l}
end Rep2
section Chain
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
def capelliCorner11OnTermSums (β : ℂ) (n : ℤ) (T : Fin 2 → Fin 2 → (Mx k r → E) → Mx k r → E) (Y : ℂ) (L : List (Term k r E)) :
    List (Term k r E) :=
  sc (fun _ s' => Y - (β - s')) (opQ (T 0 0) (sc (fun s _ => Y + (β + n - s)) L) ++ opQ (T 0 1) (shS L)) ++
    shS' (opQ (T 1 0) (sc (fun s _ => Y + (β + n - s)) L) ++ opQ (T 1 1) (shS L))
theorem AllP.capelliCorner11OnTermSums {P : (Mx k r → E) → Prop} {L : List (Term k r E)} (h : AllP P L) (β : ℂ) (n : ℤ)
    {T : Fin 2 → Fin 2 → (Mx k r → E) → Mx k r → E} (hT : ∀ a b f, P f → P (T a b f)) (Y : ℂ) :
    AllP P (capelliCorner11OnTermSums β n T Y L) :=
  ((((h.sc _).opQ (hT 0 0)).append (h.shS.opQ (hT 0 1))).sc _).append
    ((((h.sc _).opQ (hT 1 0)).append (h.shS.opQ (hT 1 1))).shS')
end Chain
section W1
open scoped ComplexConjugate
variable {k r : ℕ}
local notation "⟪" u ", " v "⟫" => herm (Hpk k r) u v
variable {l : Fin r}
local notation "𝐞" => bvec (eI k r l)
local notation "𝐬" => bvec (esI k r l)
end W1
section Generic
def xAB {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (k r : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ)
    (i : Fin (r + 1)) (J : Mx k r → E) (g : Mx k r) (Y Y' : ℂ) (A B : Fin 2 × Fin 2) : E :=
  (Y' - Y) • (tL k r z z' i Y' A.1 B.1 (tL k r z z' i Y A.2 B.2 J) g -
      tL k r z z' i Y A.2 B.2 (tL k r z z' i Y' A.1 B.1 J) g) -
    (tL k r z z' i Y' A.2 B.1 (tL k r z z' i Y A.1 B.2 J) g - tL k r z z' i Y A.2 B.1 (tL k r z z' i Y' A.1 B.2 J) g)
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [NormedSpace ℂ Wp] [NormedAddCommGroup Wq] [NormedSpace ℂ Wq]
end Generic
section Cont
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
end Cont
end Formalism.FourierDecayAlt.P.Qx7
namespace Formalism.FourierDecayAlt.P
end Formalism.FourierDecayAlt.P


