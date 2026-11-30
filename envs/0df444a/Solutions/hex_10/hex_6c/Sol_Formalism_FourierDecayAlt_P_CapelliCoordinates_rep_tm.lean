-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CapelliCoordinates.rep_tm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T07:41:16.962743+00:00
-- url     : https://prove2.me/submissions/00a6d322-6107-4daa-be57-b0f753fd5c5a

import Definitions.hex_41.hex_47.Def_Formalism_HermitianCurvature_FrameMinor
import Definitions.hex_ba.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorRepresentations
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_fa.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliCoordinates
import Theorems.hex_3c.hex_c9.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_Sup_add
import Theorems.hex_2e.hex_54.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_rep_econj
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_e0.hex_37.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_add
import Theorems.hex_ae.hex_e1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_rep_algebraMap
import Theorems.hex_dd.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_add
import Theorems.hex_61.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_add
import Theorems.hex_b7.hex_48.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_add
import Theorems.hex_1c.hex_aa.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_add
import Theorems.hex_36.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Matrix Finset
open scoped ContDiff
noncomputable section
namespace Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace CapelliCoordinates
section Parts
variable {n : ℕ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
end Parts
section Sup
variable {k r : ℕ} {i : Fin (r + 1)}
end Sup
section Lin
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {i : Fin (r + 1)} {D : Set (Mx k r)}
end Lin
end CapelliCoordinates
namespace CapelliCoordinates
section Cap
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {i : Fin (r + 1)} {D : Set (Mx k r)}
end Cap
end CapelliCoordinates
namespace CapelliCoordinates
section Frame
variable {k r : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {D : Set (Mx k r)}
private theorem operator_rep_add {i : Fin (r + 1)} {X Y : Module.End ℂ (SV k r i D E)}
    {T S : (Mx k r → E) → Mx k r → E} (hX : OperatorRepresentations.Rep X T) (hY : OperatorRepresentations.Rep Y S) :
    OperatorRepresentations.Rep (X + Y) (fun f x => T f x + S f x) :=
  ⟨hX.1.add hY.1, fun φ g hg => by simp [hX.2 φ g hg, hY.2 φ g hg]⟩
private theorem congrHermitianCurvature {i : Fin (r + 1)} {X : Module.End ℂ (SV k r i D E)}
    {T S : (Mx k r → E) → Mx k r → E} (h : OperatorRepresentations.Rep X T) (e : ∀ f x, T f x = S f x) : OperatorRepresentations.Rep X S := by
  have : S = T := funext fun f => funext fun x => (e f x).symm
  subst this
  exact h
end Frame
end CapelliCoordinates
end Formalism.FourierDecayAlt.P
end
end

set_option autoImplicit false
open Matrix Finset
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.CapelliCoordinates
variable {k r : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {D : Set (Mx k r)}
namespace Formalism.FourierDecayAlt.P.CapelliCoordinates
theorem _root_.solution (hD : IsOpen D) {m : ℕ} (Bs : Fin m → Fin (2 * r + k + 1) → ℂ) (hB : ∀ a, inWb k r (Bs a))
    (P Q : Matrix (Fin (mdim k r (Fin.last r))) (Fin (mdim k r (Fin.last r))) ℂ)
    (ι : Fin m → Fin (mdim k r (Fin.last r))) (hι : Function.Injective ι)
    (hP : ∀ a c, P c (ι a) = Bs a (posL k r (Fin.last r) c))
    (hQ : ∀ b d, Q (ι b) d = herm (Hpk k r) (bvec (posL k r (Fin.last r) d)) (Bs b)) (u : ℂ) (a b : Fin m) :
    OperatorRepresentations.Rep (Tm (Econj (EV k r (Fin.last r) D E) P Q) u (ι a) (ι b))
      (fun y : Mx k r → E => (if id a = id b then u • y else 0) + RZ (Hpk k r) (unitB (Hpk k r) Bs (id a) (id b)) y) := by
  have he := rep_econj (E := E) hD Bs hB P Q ι hP hQ a b
  unfold Tm
  by_cases hab : a = b
  · subst hab
    rw [if_pos rfl]
    exact congrHermitianCurvature (operator_rep_add (OperatorRepresentations.rep_algebraMap u) he) (fun f x => by simp)
  · rw [if_neg (fun h => hab (hι h)), zero_add]
    exact congrHermitianCurvature he (fun f x => by simp [hab])
end Formalism.FourierDecayAlt.P.CapelliCoordinates
