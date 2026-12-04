-- Prove2me | Definitions.hex_e1.hex_50.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_ExistsLeftInvOfIndep
-- name    : Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_ExistsLeftInvOfIndep
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T04:42:54.891156+00:00
-- url     : https://prove2.me/theorems/e150e6d8-6b02-53fa-9500-c944fdbdf39e
-- title:
--   Exists Left Inv Of Indep
-- statement:
--   Definitions and structural lemmas for Exists Left Inv Of Indep, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RealSeparation/ExistsLeftInvOfIndep.lean

import Definitions.hex_1e.hex_68.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_WeilFolding
import Definitions.hex_9a.hex_af.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_SobSympl
import Definitions.hex_8a.hex_90.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_EFinSmulEqOfFinPart
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Eqv MeasureTheory
  IsDedekindDomain NumberField
namespace Formalism.IndefR.Mi
set_option synthInstance.maxHeartbeats 400000
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
section Bes
variable {A T : HSp D} {ι : A.V →ₗ[D.host.E] T.V} (ψ : AddChar (AF D.host.F) ℂ) (d : BesDat A T ι)
  (P : Matrix (Fin d.ρ) (Fin T.rank) D.host.E)
def aCo (n : GA D T) (i : Fin d.ρ) : Fin d.ρ → AE D :=
  (P.map (incA D)).mulVec ((subOne T n).mulVec (ratV fun k => d.e k i))
def bCo (n : GA D T) : Fin d.ρ → AE D := (P.map (incA D)).mulVec ((subOne T n).mulVec (ratV d.z))
def CoOK (n : GA D T) : Prop :=
  (∀ i, (subOne T n).mulVec (ratV fun k => d.e k i) = (d.e.map (incA D)).mulVec (aCo d P n i)) ∧
    (subOne T n).mulVec (ratV d.z) = (d.e.map (incA D)).mulVec (bCo d P n)
def bcF (n : GA D T) : ℂ :=
  ψ (Algebra.trace (AF D.host.F) (AE D)
    ((∑ i : Fin d.ρ, ∑ j : Fin d.ρ, if j.1 = i.1 + 1 then incA D (d.c i) * aCo d P n j i else 0) +
      ∑ i : Fin d.ρ, if i.1 + 1 = d.ρ then incA D (d.c i) * bCo d P n i else 0))
variable {d P}
end Bes
end Formalism.IndefR.Mi
end


