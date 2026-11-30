-- Prove2me | solution 1 for GlobalTheory.LamTie.IsLamTieFull.isLamTie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:07:33.318491+00:00
-- url     : https://prove2.me/submissions/2fb994eb-2a1c-45bd-896d-2c6a5f5b6580

import Mathlib
import Definitions.hex_57.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsAuxiliaryHeckeCharacter
import Definitions.hex_af.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedPowSubOneLtOne
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotTeichTrivOfIsDelta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions Formalism.FrobeniusOrbits Formalism.L2.Host GlobalTheory.CMVal GlobalTheory.ToricDenom
open GlobalTheory GlobalTheory.LamTie
variable {D : D7} {N : NData D.R D.host D.what₂} (X : NTw D.R D.host D.what₂ D.LL0 N)
variable {X} {Z : LamDat D}
open GlobalTheory.LamTie.IsLamTieFull
namespace GlobalTheory.LamTie.IsLamTieFull
theorem _root_.solution (h : IsLamTieFull X Z) : IsLamTie X Z := fun i hi =>
  let ⟨h0, ι, h1, h2, _⟩ := h i hi
  ⟨h0, ι, h1, h2⟩
end GlobalTheory.LamTie.IsLamTieFull
