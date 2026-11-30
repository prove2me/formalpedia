-- Prove2me | solution 1 for PositivityTheory.Xgn.A_fam_good2.gens_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:04:37.428312+00:00
-- url     : https://prove2.me/submissions/25366461-43f4-4583-81b9-6589a48fc140

import Mathlib
import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatticeFamily
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_de.hex_28.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeFamilyModelBundlesStatement
import Definitions.hex_6f.hex_30.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeGoodBaseChangeStatement
import Definitions.hex_49.hex_fd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XChartNoethFrac
import Definitions.hex_49.hex_62.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XFamConstr
import Definitions.hex_17.hex_bf.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ImageLatticeBaseChange
import Definitions.hex_57.hex_ec.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_KernelLatticeBaseChange
import Definitions.hex_38.hex_d8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSummandOfQuot
import Definitions.hex_53.hex_67.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XDotdualBc
import Definitions.hex_c2.hex_60.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_SmulMemSpan
import Theorems.hex_38.hex_ae.Thm_PositivityTheory_Xgn_A_fam_good2_gens
import Theorems.hex_1d.hex_23.Thm_PositivityTheory_Xgn_t_dotdual_bc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg restrictChart fnField ck rootNum SameGeneric LatLE IsPull IsPullBC)
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_fam_good2
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
variable {V W : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup W] [Module Ω W]
variable {F : Type} [Zero F] [One F] [Fintype F] {n : ℕ} {Sg : Type} {r s : Sg → ℕ}
  (D : LieLatticeData Ω F n Sg r s) (R : Subalgebra o Ω) (hR : IsNoetherianRing R) (p : ℕ) (w : Ω)
  (χ : Sg → F → Ω) (hχ : CharData R p w χ) (hB : D.Base R p w)
include hR hχ hB
namespace PositivityTheory.Xgn.A_fam_good2
theorem _root_.solution (τ : Sg) (L : AddSubgroup (Fin (r τ) → Ω)) (hst : ∀ a ∈ R, ∀ v ∈ L, a • v ∈ L)
    (hle : ∀ m ∈ L, ∃ g, (g, m) ∈ D.Th τ) (hge : ∀ m, (0, m) ∈ D.Th τ → m ∈ L) :
    ∃ S : Finset (Fin (r τ) → Ω), L = spanOver R (S : Set (Fin (r τ) → Ω)) ∧ Submodule.span Ω (S : Set (Fin (r τ) → Ω)) = ⊤ :=
  gens R hR (PositivityTheory.Xgn.t_dotdual_bc R R (fun _ h => h) _ _ (hB.free τ).1).1 LinearMap.id
    Function.surjective_id L hst (fun m hm => ⟨m, ((hB.th τ).2.1 m).1 (hle m hm), rfl⟩) hχ.1
    fun e he => hge _ (((hB.th τ).2.2 _).2 ⟨e, he, rfl⟩)
end PositivityTheory.Xgn.A_fam_good2
