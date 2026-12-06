-- Prove2me | Definitions.hex_b9.hex_0b.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LawStep
-- name    : Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LawStep
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T19:57:38.654482+00:00
-- url     : https://prove2.me/theorems/b90bb02f-724c-56fe-889f-3300fed4474a
-- title:
--   Law Step
-- statement:
--   Definitions and structural lemmas for Law Step, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/LawStep.lean

import Definitions.hex_d8.hex_14.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_AlgebraMapAEEqZero
import Definitions.hex_1d.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_RestrictedBlockMemBlockTriangular
import Definitions.hex_8d.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_InfPartOfSplitIdem
import Definitions.hex_af.hex_d5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SplitOrInertP
import Definitions.hex_43.hex_0d.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceFinal
import Definitions.hex_b5.hex_7c.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_LatSelf
import Definitions.hex_77.hex_24.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SplitLinF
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
open Formalism.IndefR.Datum
open scoped TensorProduct
namespace Formalism.IndefR.Fin.LevelGroupLemmas
open Formalism.IndefR.Fin.LevelGroupLemmas.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
def epsP (P : Finset (Formalism.L2.DIV.Pl D.host.E)) : AF D.host.F := ∑ PP ∈ P, sA (belowPl PP) 1
section Sum
variable {P : Finset (Formalism.L2.DIV.Pl D.host.E)} {e : AE D} {es : Formalism.L2.DIV.Pl D.host.E → AE D}
end Sum
section Chain
variable {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D} {χS χT : (AE D)ˣ →* Circle}
  {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)}
  {ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E)}
  {βS : GL (Fin S.rank) (Lev.EAf D)} {βT : GL (Fin T.rank) (Lev.EAf D)}
  {P : Finset (Formalism.L2.DIV.Pl D.host.E)} {e : AE D} {es : Formalism.L2.DIV.Pl D.host.E → AE D}
def facAt (χS χT : (AE D)ˣ →* Circle) (es : Formalism.L2.DIV.Pl D.host.E → AE D) {S T : HSp D} (g : GA D S) (h : GA D T)
    (PP : Formalism.L2.DIV.Pl D.host.E) : ℂ :=
  (splitFacO χS χT (detAt (es PP) S (resG S (sA (belowPl PP) 1) g)) (detAt (es PP) T (resG T (sA (belowPl PP) 1) h)) :
    ℂ)
end Chain
end Formalism.IndefR.Fin.LevelGroupLemmas
namespace Formalism.IndefR.Fin
end Formalism.IndefR.Fin
end


