-- Prove2me | solution 1 for Formalism.L2.Col.qdf_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-09T20:37:40.220759+00:00
-- url     : https://prove2.me/submissions/701c8fa8-5faf-4f90-80f3-9d54cc62a6c3

import Definitions.hex_41.hex_14.Def_Formalism_LocalToGlobal_Columns_TwQSurj
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_d9.hex_3d.Def_Formalism_LocalToGlobal_Columns_TwQLift
import Theorems.hex_fe.hex_de.Thm_Formalism_L2_Col_qdf_sig_symm
import Theorems.hex_0d.hex_43.Thm_Formalism_L2_Col_qdLift_fst
import Theorems.hex_af.hex_41.Thm_Formalism_L2_Col_rll_locL_std
import Theorems.hex_c1.hex_0f.Thm_Formalism_UG_P_afsplit_stab_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP underPl St)
open Formalism.UG
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable {hc : Formalism.BasicNotions.CMData F E} {n : ℕ} [NeZero n] {ST SG Q : Finset (Pl E)} {K : Type} [Field K] {Θ : LevQFam E K n Q}
namespace Formalism.L2.Col
theorem _root_.solution (q : QLoc hc n Q Θ) : QLift q := by
  intro P k hk
  refine ⟨qdLift q P k, ?_, ?_, qdLift_fst q P k⟩
  · show cT (sigR hc.sig ((qv F P.1).adicCompletion F)) ((qdLift q P k : GL (Fin n) _) : Matrix (Fin n) (Fin n) _) *
        (1 : Matrix (Fin n) (Fin n) E).map (inclE (F := F) ((qv F P.1).adicCompletion F)) * ((qdLift q P k : GL (Fin n) _) : Matrix (Fin n) (Fin n) _) =
      (1 : Matrix (Fin n) (Fin n) E).map (inclE (F := F) ((qv F P.1).adicCompletion F))
    have hone : (1 : Matrix (Fin n) (Fin n) E).map (inclE (F := F) ((qv F P.1).adicCompletion F)) = 1 :=
      Matrix.map_one _ (map_zero _) (map_one _)
    have hcT : cT (sigR hc.sig ((qv F P.1).adicCompletion F)) ((qdLift q P k : GL (Fin n) _) : Matrix (Fin n) (Fin n) _) =
        ((qdLift q P k⁻¹ : GL (Fin n) _) : Matrix (Fin n) (Fin n) _) := by
      refine Matrix.ext fun i j => ?_
      show sigR hc.sig ((qv F P.1).adicCompletion F) ((q.sp P).symm (qdPair k j i)) = (q.sp P).symm (qdPair k⁻¹ i j)
      rw [qdf_sig_symm]
      rfl
    rw [hone, mul_one, hcT]
    rw [← Units.val_mul, qdLift, qdLift, ← map_mul]
    have : qdPairGL k⁻¹ * qdPairGL k = 1 := Units.ext (by
      have h := qdPair_mul_inv k⁻¹
      rw [inv_inv] at h
      exact h)
    rw [this, map_one, Units.val_one]
  · rw [rll_locL_std, Formalism.UG.P.afsplit_stab_iff]
    refine ⟨fun i j => ?_, fun i j => ?_⟩
    · show (q.sp P).symm (qdPair k i j) ∈ Formalism.BasicNotions.intV E (qv F P.1)
      rw [q.sp_int, RingEquiv.apply_symm_apply]
      exact ⟨hk.1 i j, hk.2 j i⟩
    · show (q.sp P).symm (qdPair k⁻¹ i j) ∈ Formalism.BasicNotions.intV E (qv F P.1)
      rw [q.sp_int, RingEquiv.apply_symm_apply]
      refine ⟨hk.2 i j, ?_⟩
      have e : (k⁻¹⁻¹ : GL (Fin n) ((qv F P.1).adicCompletion F)) = k := inv_inv k
      show ((↑(k⁻¹⁻¹) : Matrix (Fin n) (Fin n) ((qv F P.1).adicCompletion F)) j i) ∈ _
      rw [e]
      exact hk.1 j i
end Formalism.L2.Col
