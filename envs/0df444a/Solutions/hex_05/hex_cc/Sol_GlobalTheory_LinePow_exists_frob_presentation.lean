-- Prove2me | solution 1 for GlobalTheory.LinePow.exists_frob_presentation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:22:46.859317+00:00
-- url     : https://prove2.me/submissions/0c5d6d61-b61c-48c0-a9c7-69eda814ab35

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_57.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomOfSecSecPowAppChartSec
import Definitions.hex_b9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFrobCokernelSmulHomPow
import Definitions.hex_05.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PresentationMapMono
import Definitions.hex_94.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericIsoDivisorClassIsoInvariant
import Definitions.hex_b4.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineOfQuasiAffine
import Definitions.hex_6f.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankOneCokernelKilled
import Theorems.hex_c1.hex_26.Thm_GlobalTheory_LinePow_cls_div_powHom
import Theorems.hex_1f.hex_ea.Thm_GlobalTheory_LinePow_cls_div_ofRankOne
import Theorems.hex_87.hex_a1.Thm_GlobalTheory_LinePow_c1_isLB_root_powMod_eq_nsmul
import Theorems.hex_a8.hex_4b.Thm_GlobalTheory_LinePow_isFrob_cokernel_powHom
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_f0.hex_b5.Thm_GlobalTheory_LinePow_isVB_powMod
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.DegreeFormula Formalism.MainNotions.LatticeTransfer Formalism.MainNotions.WeightThresholdDefs
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains
open GlobalTheory.LinePow
namespace GlobalTheory.LinePow
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) [Fact p.Prime] [CharZero O] [CharP (ResidueField O) p] (B : GlobalTheory.Vert.Model O), GlobalTheory.IsNormalScheme B.X → ∀ (E E' : B.X.Modules) (hE : GlobalTheory.VB.IsVB E 1) (hE' : GlobalTheory.VB.IsVB E' 1) (ψ : E' ⟶ E) [IsIso (B.genRes.map ψ)] (g : Γ(B.X, ⊤)), IsRootOfP p g p → Kills g (cokernel ψ) → ∃ (F F' : B.X.Modules) (hF : GlobalTheory.VB.IsVB F 1) (hF' : GlobalTheory.VB.IsVB F' 1) (χ : F' ⟶ F) (_ : IsIso (B.genRes.map χ)), IsFrob p (cokernel ψ) (cokernel χ) ∧ (B.toITh p).c1 (((GlobalTheory.Vert.Model.FlagPair.ofRankOne (GlobalTheory.Vert.Model.GenIso.ofHom χ) hF hF').toFPair p).x 0) = (p : ℚ) • (B.toITh p).c1 (((GlobalTheory.Vert.Model.FlagPair.ofRankOne (GlobalTheory.Vert.Model.GenIso.ofHom ψ) hE hE').toFPair p).x 0) ∧ (B.toITh p).c1 (((GlobalTheory.Vert.Model.FlagPair.ofRankOne (GlobalTheory.Vert.Model.GenIso.ofHom χ) hF hF').toFPair p).x' 0) = (p : ℚ) • (B.toITh p).c1 (((GlobalTheory.Vert.Model.FlagPair.ofRankOne (GlobalTheory.Vert.Model.GenIso.ofHom ψ) hE hE').toFPair p).x' 0) ∧ ((GlobalTheory.Vert.Model.FlagPair.ofRankOne (GlobalTheory.Vert.Model.GenIso.ofHom χ) hF hF').toFPair p).Dv 0 = (p : ℚ) • ((GlobalTheory.Vert.Model.FlagPair.ofRankOne (GlobalTheory.Vert.Model.GenIso.ofHom ψ) hE hE').toFPair p).Dv 0 := by
  intro O _ _ _ p _ _ _ B _ E E' hE hE' ψ _ g hg hk
  refine ⟨powMod E p, powMod E' p, isVB_powMod hE p, isVB_powMod hE' p, powHom hE hE' ψ p,
    isIso_pullback_powHom B.gen.ι hE hE' ψ p, isFrob_cokernel_powHom hE hE' ψ p hg hk,
    c1_isLB_root_powMod_eq_nsmul hE p, c1_isLB_root_powMod_eq_nsmul hE' p, ?_⟩
  change GlobalTheory.Vert.Model.toQ _ = (p : ℚ) • GlobalTheory.Vert.Model.toQ _
  rw [cls_div_ofRankOne, cls_div_ofRankOne, cls_div_powHom, map_nsmul, Nat.cast_smul_eq_nsmul]
end GlobalTheory.LinePow
