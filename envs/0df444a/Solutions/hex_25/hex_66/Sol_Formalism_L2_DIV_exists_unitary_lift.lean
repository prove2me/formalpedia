-- Prove2me | solution 1 for Formalism.L2.DIV.exists_unitary_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:35:22.137182+00:00
-- url     : https://prove2.me/submissions/cdb776e2-d604-4612-a182-1f2328f37148

import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_5e.hex_1a.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_LevelSubgroupFiniteAdelicStandard
import Definitions.hex_8e.hex_04.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stabstd
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_ed.hex_b1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsSpan
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_6a.hex_2c.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEasy
import Definitions.hex_53.hex_7d.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsEquiv
import Definitions.hex_17.hex_37.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Stdform
import Definitions.hex_ab.hex_e5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsScale
import Definitions.hex_3b.hex_a3.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsDual
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_bd.hex_02.Def_Formalism_LocalRingCardinality_MinkMEqMinkowskiNumber
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Theorems.hex_ea.hex_a2.Thm_Formalism_L2_DIV_sigS_sigS
import Theorems.hex_11.hex_29.Thm_Formalism_L2_DIV_resS_sigS_eq_zero_iff
import Theorems.hex_48.hex_b0.Thm_Formalism_L2_DIV_isConjPl_conjPl
import Theorems.hex_9b.hex_6c.Thm_Formalism_L2_DIV_isUnit_matrix_of_resS
import Theorems.hex_10.hex_6a.Thm_Formalism_L2_DIV_cT_cT
import Theorems.hex_68.hex_72.Thm_Formalism_L2_DIV_cT_add
import Theorems.hex_eb.hex_65.Thm_Formalism_L2_DIV_cT_smul
import Theorems.hex_40.hex_c3.Thm_Formalism_L2_DIV_unitary_of_herm
import Theorems.hex_28.hex_06.Thm_Formalism_L2_DIV_map_smulR
import Theorems.hex_eb.hex_02.Thm_Formalism_L2_DIV_det_cT
import Theorems.hex_d1.hex_42.Thm_Formalism_L2_DIV_exists_selector
import Theorems.hex_34.hex_28.Thm_Formalism_L2_DIV_exists_matrix_lift
import Theorems.hex_75.hex_93.Thm_Formalism_L2_DIV_resS_sigS_selector
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions Formalism.L2.Herm
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
set_option maxHeartbeats 800000
namespace Formalism.L2.DIV
theorem _root_.solution (hc : CMData F E) (G : GL (Fin n) (intAf F E))
    (hGh : cT (sigS hc) (G : Matrix (Fin n) (Fin n) (intAf F E)) = (G : Matrix (Fin n) (Fin n) (intAf F E)))
    (T : Finset (Pl E)) (hT : IsSplitSet T) (y : ∀ PP : ↥T, GL (Fin n) (kP PP.1)) :
    ∃ z : GL (Fin n) (intAf F E),
      cT (sigS hc) (z : Matrix (Fin n) (Fin n) (intAf F E)) * (G : Matrix (Fin n) (Fin n) (intAf F E)) *
        (z : Matrix (Fin n) (Fin n) (intAf F E)) = (G : Matrix (Fin n) (Fin n) (intAf F E)) ∧
      ∀ PP : ↥T, bc (resS F PP.1) z = y PP := by
  classical
  obtain ⟨c, hc1, hc2⟩ := exists_selector F T
  obtain ⟨hs1, hs2⟩ := resS_sigS_selector hc hc1 hc2
  obtain ⟨Y, hY⟩ := exists_matrix_lift F T (fun PP => ((y PP : GL (Fin n) (kP PP.1)) : Matrix (Fin n) (Fin n) (kP PP.1)))
  have hsplit : ∀ QQ ∈ T, conjPl QQ ∉ T := fun QQ hQ h => hT QQ hQ _ h (isConjPl_conjPl QQ)
  set g : Matrix (Fin n) (Fin n) (intAf F E) := (G : Matrix (Fin n) (Fin n) (intAf F E)) with hg
  set M : Matrix (Fin n) (Fin n) (intAf F E) := Y - 1 with hM
  set N : Matrix (Fin n) (Fin n) (intAf F E) := c • (g * M) + sigS hc c • (cT (sigS hc) M * g) with hN
  have hNh : cT (sigS hc) N = N := by
    rw [hN, cT_add, cT_smul, cT_smul, cT_mul, cT_mul, cT_cT _ (sigS_sigS hc), sigS_sigS, hGh, add_comm]
  have hNbar : ∀ QQ : Pl E, N.map (resS F QQ) = resS F QQ c • (g.map (resS F QQ) * M.map (resS F QQ)) +
      resS F QQ (sigS hc c) • ((cT (sigS hc) M).map (resS F QQ) * g.map (resS F QQ)) := by
    intro QQ
    rw [hN, Matrix.map_add _ (map_add _), map_smulR, map_smulR, Matrix.map_mul, Matrix.map_mul]
  have hgdet : ∀ QQ : Pl E, (g.map (resS F QQ)).det ≠ 0 := by
    intro QQ
    have : IsUnit (g.map (resS F QQ)) := ⟨bc (resS F QQ) G, rfl⟩
    exact ((Matrix.isUnit_iff_isUnit_det _).1 this).ne_zero
  have hone : ∀ QQ : Pl E, (1 : Matrix (Fin n) (Fin n) (intAf F E)).map (resS F QQ) = 1 := fun QQ =>
    Matrix.map_one _ (map_zero _) (map_one _)
  have hYM : Y = 1 + M := by rw [hM]; abel
  have hPbar1 : ∀ QQ (h : QQ ∈ T), (g + c • N).map (resS F QQ) =
      g.map (resS F QQ) * ((y ⟨QQ, h⟩ : GL (Fin n) (kP QQ)) : Matrix (Fin n) (Fin n) (kP QQ)) := by
    intro QQ h
    rw [Matrix.map_add _ (map_add _), map_smulR, hNbar, hc1 QQ h, hs2 QQ (hsplit QQ h), one_smul, one_smul,
      zero_smul, add_zero, ← hY ⟨QQ, h⟩, hYM, Matrix.map_add _ (map_add _), hone, Matrix.mul_add, Matrix.mul_one]
  have hPbar2 : ∀ QQ : Pl E, QQ ∉ T → (g + c • N).map (resS F QQ) = g.map (resS F QQ) := by
    intro QQ h
    rw [Matrix.map_add _ (map_add _), map_smulR, hc2 QQ h, zero_smul, add_zero]
  have hQbar2 : ∀ QQ : Pl E, conjPl QQ ∉ T → (g + sigS hc c • N).map (resS F QQ) = g.map (resS F QQ) := by
    intro QQ h
    rw [Matrix.map_add _ (map_add _), map_smulR, hs2 QQ h, zero_smul, add_zero]
  have hQbar1 : ∀ QQ : Pl E, conjPl QQ ∈ T → (g + sigS hc c • N).map (resS F QQ) =
      (cT (sigS hc) Y).map (resS F QQ) * g.map (resS F QQ) := by
    intro QQ h
    have hQT : QQ ∉ T := fun h' => hsplit QQ h' h
    rw [Matrix.map_add _ (map_add _), map_smulR, hNbar, hc2 QQ hQT, hs1 QQ h, one_smul, one_smul,
      zero_smul, zero_add, hYM, cT_add, cT_one, Matrix.map_add _ (map_add _), hone, Matrix.add_mul, Matrix.one_mul]
  have hPu : IsUnit (g + c • N) := by
    refine isUnit_matrix_of_resS hc _ fun QQ => ?_
    by_cases h : QQ ∈ T
    · rw [hPbar1 QQ h, Matrix.det_mul]
      refine mul_ne_zero (hgdet QQ) ?_
      exact ((Matrix.isUnit_iff_isUnit_det _).1 (y ⟨QQ, h⟩).isUnit).ne_zero
    · rw [hPbar2 QQ h]; exact hgdet QQ
  have hQu : IsUnit (g + sigS hc c • N) := by
    refine isUnit_matrix_of_resS hc _ fun QQ => ?_
    by_cases h : conjPl QQ ∈ T
    · rw [hQbar1 QQ h, Matrix.det_mul]
      refine mul_ne_zero ?_ (hgdet QQ)
      have e : ((cT (sigS hc) Y).map (resS F QQ)).det = resS F QQ (sigS hc Y.det) := by
        rw [← det_cT]
        exact (RingHom.map_det (resS F QQ) _).symm
      rw [e]
      intro h0
      have h1 := (resS_sigS_eq_zero_iff hc (isConjPl_conjPl QQ).symm _).1 h0
      rw [RingHom.map_det] at h1
      have h2 : ((resS F (conjPl QQ)).mapMatrix Y) = Y.map (resS F (conjPl QQ)) := rfl
      rw [h2, hY ⟨_, h⟩] at h1
      exact ((Matrix.isUnit_iff_isUnit_det _).1 (y ⟨conjPl QQ, h⟩).isUnit).ne_zero h1
    · rw [hQbar2 QQ h]; exact hgdet QQ
  obtain ⟨Pu, hPu'⟩ := hPu
  obtain ⟨Qu, hQu'⟩ := hQu
  refine ⟨G⁻¹ * Pu * Qu⁻¹ * G, unitary_of_herm (sigS hc) (sigS_sigS hc) G Pu Qu N c hGh hNh hPu' hQu', fun PP => ?_⟩
  rw [map_mul, map_mul, map_mul, map_inv, map_inv]
  have e1 : bc (resS F PP.1) Qu = bc (resS F PP.1) G := by
    apply Units.ext
    show (Qu : Matrix (Fin n) (Fin n) (intAf F E)).map (resS F PP.1) = g.map (resS F PP.1)
    rw [hQu', hQbar2 PP.1 (hsplit PP.1 PP.2)]
  have e2 : bc (resS F PP.1) Pu = bc (resS F PP.1) G * y PP := by
    apply Units.ext
    show (Pu : Matrix (Fin n) (Fin n) (intAf F E)).map (resS F PP.1) = g.map (resS F PP.1) * _
    rw [hPu', hPbar1 PP.1 PP.2]
  rw [e1, e2]
  group
end Formalism.L2.DIV
