-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Cone.Id.Gen.conj
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:27:54.997024+00:00
-- url     : https://prove2.me/submissions/2dafaa24-bf69-4716-8918-cb5e5079fcd6

import Definitions.hex_f4.hex_e3.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_ArchCone
import Definitions.hex_1d.hex_41.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_VaceigenDual
import Definitions.hex_3b.hex_71.Def_Development_WeilBound_ThetaLifts_LocalTheory_ConeShifts_IdealA
import Theorems.hex_94.hex_bc.Thm_PositivityTheory_ThKG_Loc_Cone_Id_cj_inv
import Theorems.hex_ac.hex_07.Thm_PositivityTheory_ThKG_Loc_Cone_Id_inAt_cj
import Theorems.hex_ed.hex_49.Thm_PositivityTheory_ThKG_Loc_Cone_Id_inAt_iff
import Theorems.hex_45.hex_72.Thm_PositivityTheory_ThKG_Loc_Cone_Id_vl_of_inAt
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Cone PositivityTheory.ThKG.Loc.Cone.Id
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes WithZero
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Idele
open Formalism.L2.Host (IsUnitAt IsUnifAt atFin unif unif_spec)
open FractionalIdeal (count)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable (hσ : ∀ x, σ (σ x) = x)
theorem solution {P T : Finset (Pl F)} {𝔞 : FI E} (h0 : 𝔞 ≠ 0) {l : (AE F E)ˣ} (h : Gen P 𝔞 T l) :
    Gen P (cj hσ 𝔞) T (Units.map (cA σ : AE F E →* AE F E) l) := by
  refine ⟨h.dis, ?_, fun v hv => ?_, fun w => vl_of_inAt ?_ ?_⟩
  · have : ∀ x : AE F E, infTens F E (cA σ x) = Algebra.TensorProduct.map (AlgHom.id F (Ainf F)) σ (infTens F E x) := fun x => by
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul a e => rfl
      | add x y hx hy => simp only [map_add, hx, hy]
    change infTens F E (cA σ l) = 1
    rw [this, h.inf, map_one]
  · have := congrArg (cA σ) (h.off v hv)
    rwa [map_smul, map_smul, map_one] at this
  · exact inAt_cj hσ h0 (inAt_iff.2 fun u _ => (h.vl u).le)
  · rw [← cj_inv hσ h0]
    refine inAt_cj hσ (inv_ne_zero h0) (x := ((l⁻¹ : (AE F E)ˣ) : AE F E)) (inAt_iff.2 fun u _ => le_of_eq ?_)
    have a3 : Valued.v (cp F u l) * Valued.v (cp F u ((l⁻¹ : (AE F E)ˣ) : AE F E)) = 1 := by
      rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
    rw [h.vl] at a3
    rw [FractionalIdeal.count_inv, neg_neg, eq_inv_of_mul_eq_one_right a3, ← exp_neg, neg_neg]
