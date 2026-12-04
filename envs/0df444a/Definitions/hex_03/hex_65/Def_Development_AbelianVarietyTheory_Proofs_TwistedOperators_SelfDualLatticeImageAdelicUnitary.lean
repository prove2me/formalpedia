-- Prove2me | Definitions.hex_03.hex_65.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SelfDualLatticeImageAdelicUnitary
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_SelfDualLatticeImageAdelicUnitary
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T06:30:22.746613+00:00
-- url     : https://prove2.me/theorems/03653e66-81f0-50ee-b57d-8ca34cddf187
-- title:
--   Self Dual Lattice Image Adelic Unitary
-- statement:
--   Definitions and structural lemmas for Self Dual Lattice Image Adelic Unitary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SelfDualLatticeImageAdelicUnitary.lean

import Mathlib
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Lev Formalism.IndefR.Links Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
open Formalism.IndefR.Datum (IsSelfDualC)
open GlobalTheory.IndefiniteRowSideFullHecke.FlatSpaceComponents GlobalTheory.AdIsom
open scoped TensorProduct
namespace GlobalTheory.AdIsomImage
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.NormSum.AdLattice (lat)
section Ring
variable {A : Type} [CommRing A] {n : ℕ}
end Ring
variable {D : D7}
end GlobalTheory.AdIsomImage
end


