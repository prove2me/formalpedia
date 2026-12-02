-- Prove2me | Definitions.hex_84.hex_31.Def_Development_EtaleCohomology_EtaleSheaves_IdemCoverPf
-- name    : Development_EtaleCohomology_EtaleSheaves_IdemCoverPf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-02T09:39:38.903207+00:00
-- url     : https://prove2.me/theorems/8431117c-ad4b-520f-8e03-cb2153877029
-- title:
--   Idem Cover Pf
-- statement:
--   Definitions and structural lemmas for Idem Cover Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IdemCoverPf.lean

import Definitions.hex_50.hex_0c.Def_Development_EtaleCohomology_EtaleSheaves_DomCoverPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory
namespace LateralTheory.E.IdemCoverPf
variable (C : Type) [CommRing C]
abbrev P := ∀ p : PrimeSpectrum C, C ⧸ p.asIdeal
open Classical in

def e (c : C) : P C := fun p => if c ∈ p.asIdeal then 1 else 0
abbrev D := Algebra.adjoin C (Set.range (e C))
variable {C}
def Ei (c : C) : D C := ⟨e C c, Algebra.subset_adjoin ⟨c, rfl⟩⟩
section Loc
variable (r : Ideal (D C)) [r.IsPrime]
local notation "L" => Localization.AtPrime r
end Loc
end LateralTheory.E.IdemCoverPf


