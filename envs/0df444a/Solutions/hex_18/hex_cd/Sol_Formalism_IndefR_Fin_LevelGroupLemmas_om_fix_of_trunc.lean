-- Prove2me | solution 1 for Formalism.IndefR.Fin.LevelGroupLemmas.om_fix_of_trunc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T01:46:28.367888+00:00
-- url     : https://prove2.me/submissions/f2b6327c-1dab-41b8-bbae-c29d7bf8e99f

import Definitions.hex_23.hex_97.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_ActsLinOfSplitLin
import Definitions.hex_52.hex_94.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_IdemUniq
import Definitions.hex_33.hex_d7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_TendstoCut
import Definitions.hex_03.hex_57.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FstACoordOfInfPart
import Theorems.hex_ee.hex_c7.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_om_fix_of_tendsto
import Theorems.hex_c0.hex_dd.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_tendsto_trunc
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open Filter Topology Classical
open scoped TensorProduct
open Formalism.IndefR.Datum
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace Formalism.IndefR.Fin.LevelGroupLemmas
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D} {χS χT : (AE D)ˣ →* Circle}
    {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)} (hW : IsWeilDatumO ψ S T χS χT om) {f₀ : WO S T → ℂ}
    (hf₀ : IsThetaFunO ψ S T f₀) {g : GA D S} {h : GA D T} (hg : g ∈ GfC S) (hh : h ∈ GfC T)
    (k : Finset (HeightOneSpectrum (𝓞 D.host.F)) → GA D S) (k' : Finset (HeightOneSpectrum (𝓞 D.host.F)) → GA D T)
    (hk : ∀ A, Formalism.L2.Theta.mt S (k A) = 1 + algebraMap (AF D.host.F) (AE D) (idemS A) • (Formalism.L2.Theta.mt S g - 1))
    (hki : ∀ A, Formalism.L2.Theta.mt S (k A)⁻¹ =
      1 + algebraMap (AF D.host.F) (AE D) (idemS A) • (Formalism.L2.Theta.mt S g⁻¹ - 1))
    (hk' : ∀ A, Formalism.L2.Theta.mt T (k' A) = 1 + algebraMap (AF D.host.F) (AE D) (idemS A) • (Formalism.L2.Theta.mt T h - 1))
    (hki' : ∀ A, Formalism.L2.Theta.mt T (k' A)⁻¹ =
      1 + algebraMap (AF D.host.F) (AE D) (idemS A) • (Formalism.L2.Theta.mt T h⁻¹ - 1))
    (hfix : ∀ A, om (k A, k' A) f₀ = f₀) : om (g, h) f₀ = f₀ :=
  om_fix_of_tendsto hW hf₀ (fun A => (k A, k' A)) (g, h)
    ((tendsto_trunc hg k hk hki).prodMk_nhds (tendsto_trunc hh k' hk' hki')) hfix
end Formalism.IndefR.Fin.LevelGroupLemmas
