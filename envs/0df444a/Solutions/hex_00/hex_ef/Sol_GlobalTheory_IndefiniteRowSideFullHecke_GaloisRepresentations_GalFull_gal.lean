-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.GaloisRepresentations.GalFull.gal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:40:31.631994+00:00
-- url     : https://prove2.me/submissions/ea4ada50-288e-4f05-9cea-2c7b857d559d

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_9e.hex_38.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_GaloisRepresentations

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.GaloisRepresentations
open Formalism.BasicNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂) (A : NAut N)
namespace GlobalTheory.IndefiniteRowSideFullHecke.GaloisRepresentations
namespace GalFull
theorem _root_.solution (h : GalFull N A) : Gal N A := fun i =>
  ⟨fun a π ha hc hr =>
    let ⟨⟨r, h₁, _⟩, h₂⟩ := (h i).1 a π ha hc hr
    ⟨⟨r, h₁⟩, fun w _ => h₂ w⟩, (h i).2⟩
end GalFull
end GlobalTheory.IndefiniteRowSideFullHecke.GaloisRepresentations
