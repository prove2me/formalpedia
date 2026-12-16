-- Prove2me | Definitions.hex_32.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsClosedIUnionCell
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsClosedIUnionCell
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T20:02:22.367488+00:00
-- url     : https://prove2.me/theorems/327b7ad7-33a3-5818-bc85-c1eb2788de1b
-- title:
--   Is Closed IUnion Cell
-- statement:
--   Definitions and structural lemmas for Is Closed IUnion Cell, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsClosedIUnionCell.lean

import Mathlib
import Definitions.hex_44.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompGvec
import Definitions.hex_0a.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AffineChartOfLeftInverseMatrix
import Theorems.hex_b5.hex_52.Thm_GlobalTheory_AbLaw_MulN_isPullback_baseChange
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_e9.hex_39.Thm_GlobalTheory_FamSiegel_baseChange
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_c6.hex_bb.Thm_GlobalTheory_GtBaseChange_HasWeight_baseChange
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_57.hex_89.Thm_GlobalTheory_IsSymplecticBasis_baseChange
import Theorems.hex_18.hex_bc.Thm_GlobalTheory_KerPow_LocGen_baseChange
import Theorems.hex_fd.hex_91.Thm_GlobalTheory_PolSpread_GrpModel_baseChange
import Theorems.hex_94.hex_7b.Thm_GlobalTheory_ProjSpace_isPullback_baseChange
import Theorems.hex_b2.hex_ff.Thm_GlobalTheory_ProjSpace_mem_spOpen
import Theorems.hex_61.hex_8a.Thm_GlobalTheory_PureType_IsHomFamily_baseChange
import Theorems.hex_2c.hex_d9.Thm_GlobalTheory_Reg_Reframe_baseChange
import Theorems.hex_a3.hex_ac.Thm_GlobalTheory_SegreCoord_Loc_baseChange
import Theorems.hex_4b.hex_31.Thm_GlobalTheory_SplitCells_lin_hom
import Theorems.hex_05.hex_23.Thm_GlobalTheory_ThetaTranslate_IsPhiTranslate_lin
import Theorems.hex_59.hex_e3.Thm_GlobalTheory_WeightGen_exists_mem_chart
import Theorems.hex_6f.hex_ce.Thm_GlobalTheory_ZM_Coord_baseChange
import Theorems.hex_27.hex_6a.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_pt
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.LocM GlobalTheory.LieMet GlobalTheory.DRFlag GlobalTheory.GrCl
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.FlagMod (ev tanPull initSpan)
open GlobalTheory.FlagEmb (plN plk lform LeftInv)
open GlobalTheory.ProjSpace (pt)
noncomputable section
namespace GlobalTheory.GrCl
section CellsInP
open MvPolynomial
open GlobalTheory.ProjSpace (grading spMap_pt pt_str_assoc pt_baseChange pt_eq_pt_iff span_range_comp_eq_top exists_mem_chart
  pt_preimage_basicOpen isPullback_baseChange baseChange mem_spOpen)
open GlobalTheory.SplitCells (lin lin_hom)
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R S : Type} [CommRing R] [CommRing S] {N : ℕ} {ρ : R →+* S} {J : Type} {ξ : J → Fin (N + 1) → S}
  {ℓ : J → Fin (N + 1) → R}
end CellsInP
end GlobalTheory.GrCl


