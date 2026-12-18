-- Prove2me | solution 1 for GlobalTheory.T.prechain_pullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T03:27:55.887373+00:00
-- url     : https://prove2.me/submissions/e566f271-fb80-478f-8f6a-2c4819cb6268

import Mathlib
import Definitions.hex_3a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrechainPullback
import Definitions.hex_a5.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPreChain
import Definitions.hex_dc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrechainPullbackStatement
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_3d.hex_2a.Thm_GlobalTheory_ChainPts_PrePull_preChain_pull
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.GroupBplus (AffOp)
open GlobalTheory.RingChain (RChain)
open GlobalTheory.ChainPts.PullHT (pullA)
open scoped TensorProduct
open GlobalTheory.ChainPts
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) [Fact p.Prime] [CharZero O] [CharP (ResidueField O) p] (B B' : GlobalTheory.Vert.Model O) (g : GlobalTheory.Vert.Model.Hom B' B) (Λ : Type) [CommRing Λ] (o : ℕ) (Lie Om : AM B Λ) (π : Γ(B.X, ⊤)) (P : PreChain p o Lie Om π), ∃ (P' : PreChain p o ((pullA g.f).obj Lie) ((pullA g.f).obj Om) (g.f.appTop π)) (e : (P'.q 0).mod.V ≅ (Scheme.Modules.pullback g.f).obj (P.q 0).mod.V) (e' : (cokernel P'.j).V ≅ (Scheme.Modules.pullback g.f).obj (cokernel P.j).V), P'.j.hom ≫ e.hom = (Scheme.Modules.pullback g.f).map P.j.hom ∧ P'.ρ.hom ≫ e'.hom = (Scheme.Modules.pullback g.f).map P.ρ.hom := by
  first | exact @GlobalTheory.ChainPts.PrePull.preChain_pull | exact GlobalTheory.ChainPts.PrePull.preChain_pull | (intros; apply GlobalTheory.ChainPts.PrePull.preChain_pull <;> assumption)
end _root_.GlobalTheory.T
