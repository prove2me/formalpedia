-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FormalAlg.app_eq_zero_of_thickenings
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T04:08:05.097433+00:00
-- url     : https://prove2.me/submissions/4e5a1a67-175e-4d76-a3d9-9c7ec5f38711

import Mathlib
import Definitions.hex_73.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonzeroLocusSecMonoConst
import Definitions.hex_6f.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsIsoOfIsClosedImmersionOfThickenings
import Definitions.hex_a6.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveAlgebraisationFormalCompleteLoca
import Definitions.hex_29.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsHomogeneousXPowMulAddXPowMul
import Definitions.hex_2c.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalSectionsCompatibleSystem
import Theorems.hex_58.hex_53.Thm_GlobalTheory_CompanionTheory_FormalAlg_quadricIdeal_le_ker
import Theorems.hex_15.hex_74.Thm_GlobalTheory_CompanionTheory_FormalAlg_app_eq_zero_of_fac
import Theorems.hex_2c.hex_cd.Thm_GlobalTheory_AmpleLocal_Sc_ratio
import Theorems.hex_b8.hex_e8.Thm_GlobalTheory_CompanionTheory_FormalClosed_isIso_of_isClosedImmersion_of_thickenings
import Theorems.hex_10.hex_9d.Thm_GlobalTheory_ProjQuot_ideal_secIdeal_formSec
import Theorems.hex_1b.hex_bc.Thm_GlobalTheory_ProjSpace_On_isLB
import Theorems.hex_08.hex_25.Thm_GlobalTheory_ProjSpace_isAffineOpen_chart
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_ed.hex_c0.Thm_GlobalTheory_isIso_of_isClosedImmersion_of_thickenings
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormalAlg
namespace GlobalTheory.CompanionTheory.FormalAlg
theorem _root_.solution {R : Type} [CommRing R] [IsNoetherianRing R] (I : Ideal R)
    (hc : IsAdicComplete I R) (X : Over (Spec (CommRingCat.of R))) (hX : IsProper X.hom) {M : ℕ}
    (j : X.left ⟶ PSpace R M) (T : ℕ → Scheme.{0}) (b : ∀ e, T e ⟶ X.left)
    (p : ∀ e, T e ⟶ Spec (CommRingCat.of (R ⧸ I ^ (e + 1))))
    (hb : ∀ e, IsPullback (b e) (p e) X.hom (thick R I e)) (hq : ∀ e, QuasiCompact (b e ≫ j))
    [IsClosedImmersion j]
    (F : MvPolynomial (Fin (M + 1)) R) (hF : F.IsHomogeneous 2)
    (h : ∀ e i, ((b e ≫ j).app (chart R M i)).hom (MvPolynomial.aeval (ratio R M i) F) = 0) (i : Fin (M + 1)) :
    (j.app (chart R M i)).hom (MvPolynomial.aeval (ratio R M i) F) = 0 := by
  let K := GlobalTheory.ThickeningDetermines.secIdeal (On_isLB R M (2 : ℕ)) (formSec 2 F hF)
  have hle : ∀ e, Scheme.Hom.ker K.subschemeι ≤ Scheme.Hom.ker (b e ≫ j) := fun e => by
    rw [K.ker_subschemeι]
    have := hq e
    exact quadricIdeal_le_ker _ F hF (h e)
  have hl : ∀ e, IsClosedImmersion.lift K.subschemeι (b e ≫ j) (hle e) ≫ K.subschemeι = b e ≫ j :=
    fun e => IsClosedImmersion.lift_fac _ _ _
  have hiso : IsIso (pullback.fst j K.subschemeι) :=
    GlobalTheory.CompanionTheory.FormalClosed.isIso_of_isClosedImmersion_of_thickenings R I hc X hX _ _ inferInstance fun e =>
      ⟨(hb e).isoPullback.inv ≫ pullback.lift (b e) _ (hl e).symm, by
        rw [Category.assoc, pullback.lift_fst]
        exact (hb e).isoPullback_inv_fst⟩
  have hfac : (inv (pullback.fst j K.subschemeι) ≫ pullback.snd j K.subschemeι) ≫ K.subschemeι = j := by
    rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc]
  have hK : (K.subschemeι.app (chart R M i)).hom (MvPolynomial.aeval (ratio R M i) F) = 0 := by
    have m : MvPolynomial.aeval (ratio R M i) F ∈ K.ideal ⟨chart R M i, isAffineOpen_chart R M i⟩ :=
      (GlobalTheory.ProjQuot.ideal_secIdeal_formSec i 2 F hF).ge (Ideal.mem_span_singleton_self _)
    rw [← K.ker_subschemeι_app] at m
    exact RingHom.mem_ker.1 m
  exact app_eq_zero_of_fac _ _ _ hfac _ _ hK
end GlobalTheory.CompanionTheory.FormalAlg
