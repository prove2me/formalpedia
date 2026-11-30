-- Prove2me | solution 1 for GlobalTheory.PullDegSymm.isPullDeg_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:08:23.662049+00:00
-- url     : https://prove2.me/submissions/305bc175-2189-4177-9f65-49bf789ebd7a

import Mathlib
import Definitions.hex_a7.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifBaseChangeSt
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_29.hex_75.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPullDegEquivApply
import Definitions.hex_ef.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniformBaseChange_Transport
import Definitions.hex_d3.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CarriesAtRev
import Definitions.hex_42.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyCubicalPull
import Definitions.hex_d1.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullDegIdentitySymm
import Theorems.hex_48.hex_63.Thm_GlobalTheory_PullDegSymm_exists_psiOn_rev
import Theorems.hex_a1.hex_ec.Thm_GlobalTheory_PullDegSymm_psi_carries_rev
import Theorems.hex_da.hex_b0.Thm_GlobalTheory_PullDegCompare_nonempty_iff
import Theorems.hex_16.hex_c1.Thm_GlobalTheory_PullDegSymm_wInv_isGen
import Theorems.hex_64.hex_6b.Thm_P2M_GlobalTheory_PullDegSymm_F_mul__5bdea22afff5
import Theorems.hex_32.hex_ee.Thm_P2M_GlobalTheory_PullDegSymm_c_eq__fa53aa95fbe0
import Theorems.hex_7a.hex_8a.Thm_P2M_GlobalTheory_PullDegSymm_w_rig__25827600b0e8
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.IndefiniteRowSideFullHecke.RigidPullbackIdentification (CarriesAt PullIdent)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PullDegSymm
open GlobalTheory GlobalTheory.PullDegSymm
namespace GlobalTheory.PullDegSymm
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] (D D' : DegPre R),
    IsPullDeg (RingHom.id R) D D' → Nonempty (IsPullDeg (RingHom.id R) D' D) := by
  intro R _ _ D D' hD
  obtain ⟨p⟩ := GlobalTheory.PullDegCompare.nonempty_iff.1 ⟨hD⟩
  obtain ⟨W, ψW, g, hg, H⟩ := p.w_psi
  obtain ⟨ψW', hψ⟩ := exists_psiOn_rev R D D' p W ψW g hg H
  exact GlobalTheory.PullDegCompare.nonempty_iff.2 ⟨⟨Finv p, cart' p, F_one' p, F_mul' p, wInv p, wInv_isGen p, w_rig' p,
    p.xe.symm, c_eq' p, ⟨W, ψW', g, hg, psi_carries_rev R D D' p W ψW g hg ψW' hψ⟩⟩⟩
end GlobalTheory.PullDegSymm
