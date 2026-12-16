-- Prove2me | Definitions.hex_30.hex_6d.Def_Development_WeilBound_CoreStatements_VolumeEquality_PiecesOf
-- name    : Development_WeilBound_CoreStatements_VolumeEquality_PiecesOf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T06:37:01.026216+00:00
-- url     : https://prove2.me/theorems/306dc1b6-0731-5522-99cb-1b4b75460e2e
-- title:
--   Pieces Of
-- statement:
--   Definitions and structural lemmas for Pieces Of, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/PiecesOf.lean

import Definitions.hex_9b.hex_e8.Def_Development_WeilBound_CoreStatements_VolumeEquality_Pieces
import Theorems.hex_3e.hex_79.Thm_Formalism_FrobeniusOrbits_SplitK_fund
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b5.hex_6c.Thm_Formalism_L2_Geo_FormsPkg_MjSat_all
import Theorems.hex_b2.hex_5f.Thm_Formalism_LatticeIndexTer_LatticeIndexDeterminant_arith
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_97.hex_b2.Thm_GlobalTheory_CommonField_HomOf_fibre
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_87.hex_fc.Thm_GlobalTheory_LocDerExt_cover
import Theorems.hex_e8.hex_34.Thm_GlobalTheory_Reg_LiftUnique_vec
import Theorems.hex_26.hex_63.Thm_GlobalTheory_TUniq_Compat_fibre
import Theorems.hex_4d.hex_33.Thm_GlobalTheory_T_cusp_volume_limit
import Theorems.hex_4f.hex_d0.Thm_GlobalTheory_T_fibre_lattice_base_change_conj
import Theorems.hex_fc.hex_d4.Thm_GlobalTheory_T_holomorphic_coords_of_generic_point
import Theorems.hex_29.hex_ea.Thm_GlobalTheory_UT_SumV_fibre
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_97.hex_da.Thm_GlobalTheory_ZV_CoordEmbed_cover
import Theorems.hex_b5.hex_ec.Thm_GlobalTheory_ZV_SegreSquare_cover
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_7f.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tie
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_e2.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_Y_LeviFormQuadraticSums_arith
import Theorems.hex_22.hex_42.Thm_SheetDecomposition_interior_iff
import Theorems.hex_ed.hex_e1.Thm_SheetDecomposition_labVal_of_over

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace SheetDecomposition
open AlgebraicGeometry CategoryTheory Limits NumberField MeasureTheory Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
variable {E : Type} [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E] {H : Host E} {D : Datum H}
  {Xo : ∀ l : Tor.Level H, Moduli D l} {l : Tor.Level H} {c : Coeff l} {Y : Model (Xo l) c (algebraMap (𝓞 c.F) c.F)}
  {II : IntersectionSystem} {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {Ω : Type} [Field Ω]
  [Algebra ℚ Ω] {W : CMType H → Type} [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)]
  {S₀ : Finset ℕ} {Dc : ComponentData II (CMType H) K J Ω W} {Hd : HodgeData Dc} {Or : CptOrigin Y S₀ Dc Hd}
  {B : BaseUnif Y Or.sm Dc.j Dc.j' Dc.n} {FF : Fin B.np → Set (Fin Dc.n → ℂ)} {d : Fin B.np → ℕ} (Z : Sheets Or B FF d)
theorem Sheets.at (m : ℕ) (t : Fin Dc.n → ℂ) (ht : t ∈ Z.V m) : CoordsAt Or.𝔐.ξ Dc.y (Z.z m t) (Z.γ m t) ∧ Or.𝔐.Interior (Z.z m t) ∧
    Or.𝔐.LabVal (Z.z m t) Or.sm (B.F (Z.pc m)).σ := by
  have hi := (interior_iff Or.𝔐 _).1 (Z.z_over m t ht ▸ B.interior _ t (Z.V_sub m ht))
  refine ⟨Z.z_coords m t ht, hi, ?_⟩
  rw [funext (B.σ_eq (Z.pc m))]
  exact labVal_of_over Or.𝔐 hi (by rw [← Category.assoc, Z.z_over m t ht, B.comp_s_eq_spMap_of_isOver _ t (Z.V_sub m ht)]) _
def Sheets.pieces (hG : Top.Given) (hF : ∀ k, (B.F k).IsFundSet (B.Γ k) (FF k)) : Pieces Or where
  np := B.np
  g := B.g
  Λ k := (B.Di k).La
  F := B.F
  Γ := B.Γ
  arith := B.arith
  FF := FF
  fund := hF
  d := d
  d_pos := Z.d_pos
  pc := Z.pc
  V := Z.V
  B := Z.Bm
  γ := Z.γ
  cover := Z.cover
  V_sub := Z.V_sub
  B_sub := Z.B_sub
  count := Z.count
  fibre m t ht := ⟨Z.z m t, (Z.at m t ht).1, (Z.at m t ht).2.1,
    ((GlobalTheory.T.fibre_lattice_base_change_conj E H _ _ Y.t Or.𝔐.t Or.𝔐.f _ _ ((B.F _).R t) ((B.F _).R t) _).1 ⟨Or.𝔐.m⟩).2
      (Z.z_over m t ht ▸ B.lat _ t (Z.V_sub m ht)), (Z.at m t ht).2.2⟩
  pot m := GlobalTheory.T.cusp_volume_limit hG E H D Xo l c Y II K J Ω W Dc Hd S₀ Or _ _ (B.F (Z.pc m)) (Z.V m) (Z.z m) (Z.γ m) (Z.cover.isOpen m)
    (Z.V_sub m) (Z.cover.hol m) (Z.at m) (B.vec S₀ Ω K J Dc.y Or.𝔐 _ _ _ (Z.cover.isOpen m) (Z.V_sub m)
      (GlobalTheory.T.holomorphic_coords_of_generic_point _ Ω Or.𝔐.ξ K J Dc.y Or.𝔐.tie Or.𝔐.all _ _ _ _ (Z.cover.isOpen m) (Z.cover.hol m) (Z.z_coords m)) (Z.z_over m))
end SheetDecomposition


