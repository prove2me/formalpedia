-- Prove2me | Definitions.hex_53.hex_e3.Def_Development_EtaleCohomology_EtaleSheaves_SheafIsomorphism_LeafSheafIsoOf
-- name    : Development_EtaleCohomology_EtaleSheaves_SheafIsomorphism_LeafSheafIsoOf
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T19:51:55.002385+00:00
-- url     : https://prove2.me/theorems/53e31e5f-4929-5f66-8444-6b0330a4e455
-- title:
--   Leaf Sheaf Iso Of
-- statement:
--   Definitions and structural lemmas for Leaf Sheaf Iso Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SheafIsomorphism/LeafSheafIsoOf.lean

import Definitions.hex_48.hex_da.Def_Development_EtaleCohomology_EtaleSheaves_SheafIsomorphism
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
namespace LateralTheory.E.LeafShIsoPf.Sh
open LateralTheory.E.LeafDegCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafShIsoPf
def LeafSecRep : Prop := ∀ (B : Scheme.{0}) (q : ℕ), ∃ e : ∀ (F : SShv B q) (U : B.Etale),
    ((H0 B q).obj ((OU B q).obj U) ⟶ F) ≃ ToType (F.val.obj (op U)),
  (∀ (F G : SShv B q) (g : F ⟶ G) (U : B.Etale) (t : (H0 B q).obj ((OU B q).obj U) ⟶ F),
    e G U (t ≫ g) = g.hom.app (op U) (e F U t)) ∧
  (∀ (F : SShv B q) (U U' : B.Etale) (a : U' ⟶ U) (t : (H0 B q).obj ((OU B q).obj U) ⟶ F),
    e F U' ((H0 B q).map ((OU B q).map a) ≫ t) = F.val.map a.op (e F U t)) ∧
  (∀ (F : SShv B q) (U : B.Etale) (t t' : (H0 B q).obj ((OU B q).obj U) ⟶ F), e F U (t - t') = e F U t - e F U t')
end LateralTheory.E.LeafShIsoPf.Sh


