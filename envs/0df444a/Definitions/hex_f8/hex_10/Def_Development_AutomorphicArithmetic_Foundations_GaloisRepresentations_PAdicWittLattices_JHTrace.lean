-- Prove2me | Definitions.hex_f8.hex_10.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_JHTrace
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_JHTrace
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T05:59:52.060173+00:00
-- url     : https://prove2.me/theorems/f8106d75-c126-536e-a837-f9b17af9ed52
-- title:
--   JHTrace
-- statement:
--   Definitions and structural lemmas for JHTrace, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicWittLattices/JHTrace.lean

import Definitions.hex_2f.hex_27.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_CubeCechEquivalences_CechCubeBaseChange_BcSumSingle
import Definitions.hex_52.hex_a6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_OmegaPullSCompRight
import Definitions.hex_36.hex_77.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_GoodCoverEigenspaces_Leaves
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.HodgeCoh GlobalTheory.CechDR PositivityTheory.AutomorphicGaloisHodgeTate.G8.HBC UpperTheory.Gal.G3.HN
set_option autoImplicit false
noncomputable section
namespace UpperTheory.Gal.G3.HeckeTraceSheaves
section Two
variable {k k' : Type} [CommRing k] [CommRing k'] {φ : k →+* k'}
end Two
section Sheaf
variable {k k' : Type} [CommRing k] [CommRing k'] {φ : k →+* k'}
  {X X' Y Y' : Scheme.{0}} {s : X ⟶ Sp k} {s' : X' ⟶ Sp k'} {g : X' ⟶ X}
  {r : Y ⟶ Sp k} {r' : Y' ⟶ Sp k'} {e : Y' ⟶ Y} {f : Y ⟶ X} {f' : Y' ⟶ X'}
def mid (he : e ≫ r = r' ≫ spMap φ) (w : e ≫ f = f' ≫ g) (a : ℕ) :
    (Scheme.Modules.pushforward f).obj (Omega r a) ⟶
      (Scheme.Modules.pushforward g).obj ((Scheme.Modules.pushforward f').obj (Omega r' a)) :=
  (Scheme.Modules.pushforward f).map (omegaPullS he a) ≫
    (Scheme.Modules.pushforwardComp e f).hom.app _ ≫
      (Scheme.Modules.pushforwardCongr w).hom.app _ ≫
        (Scheme.Modules.pushforwardComp f' g).inv.app _
end Sheaf
section Coh
end Coh
end UpperTheory.Gal.G3.HeckeTraceSheaves
end


