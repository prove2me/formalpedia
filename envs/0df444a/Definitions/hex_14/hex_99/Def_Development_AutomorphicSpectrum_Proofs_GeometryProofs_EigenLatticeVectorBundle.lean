-- Prove2me | Definitions.hex_14.hex_99.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLatticeVectorBundle
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLatticeVectorBundle
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T09:29:45.008126+00:00
-- url     : https://prove2.me/theorems/14998300-ba52-556e-9251-082d4c9a812d
-- title:
--   Eigen Lattice Vector Bundle
-- statement:
--   Definitions and structural lemmas for Eigen Lattice Vector Bundle, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/EigenLatticeVectorBundle.lean

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_cf.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeEigenVectorBundle
import Definitions.hex_dc.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeVectorBundleOfSmooth
import Definitions.hex_d3.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackCorrespondence
import Definitions.hex_54.hex_ac.Def_Formalism_LocalToGlobal_ProjectiveLattices_GenFrPfB
import Theorems.hex_a5.hex_6e.Thm_Formalism_L2_Pj_gfp_comb_iff
import Theorems.hex_1a.hex_eb.Thm_Formalism_L2_Pj_gfp_exists
import Theorems.hex_57.hex_15.Thm_Formalism_L2_Pj_gfp_inj
import Theorems.hex_cc.hex_8b.Thm_Formalism_L2_Pj_gfp_tan
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul


set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
open scoped CategoryTheory.Obj
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Flat.EigVb
section Bundle
variable {X : Scheme.{0}} {G : Over X} [GrpObj G] {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {V : Type} [AddCommGroup V] [Module Ω V]
end Bundle
section Fibre
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {U : Set (Xo.XF c)}
end Fibre
section Rank
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l}
theorem epsMul_one {R : Type} [CommRing R] : Geo.Tor.epsMul (1 : R) = RingHom.id _ := by
  ext <;> simp [Geo.Tor.epsMul]
theorem spMap_ringHomId {R : Type} [CommRing R] : spMap (RingHom.id R) = 𝟙 _ := by
  show Spec.map (CommRingCat.ofHom (RingHom.id R)) = _
  rw [CommRingCat.ofHom_id, Spec.map_id]
def gfpModel {L : Type} [Field L] {x : Sp L ⟶ Xo.X} {n : ℕ}
    {xc : ∀ m : ℕ, Chart.sp (R₀ := L) (Chart.JetR L (Fin n) m) ⟶ (Over.pullback x).obj Xo.univ.t.G}
    (hx : Chart.IsUnivChart _ n xc) : LieModel Xo.univ.t.G x (Fin n → L) where
  pt cc := Formalism.L2.Pj.gfpW xc cc
  tan cc := (Formalism.L2.Pj.gfp_tan hx cc).2
  inj a b h := Formalism.L2.Pj.gfp_inj hx (congrArg (fun k => k.left) h)
  onto v hv := by
    obtain ⟨cc, h⟩ := Formalism.L2.Pj.gfp_exists hx v.left ⟨Over.w v, hv⟩
    exact ⟨cc, Over.OverMorphism.ext h.symm⟩
  add a b := by
    obtain ⟨u, hu, hp⟩ := (Formalism.L2.Pj.gfp_comb_iff hx ![a, b] ![1, 1] (a + b)).2 (by simp [Fin.sum_univ_two])
    have h0 : u 0 = Formalism.L2.Pj.gfpW xc a := Over.OverMorphism.ext ((hu 0).trans (by
      simp [epsMul_one, spMap_ringHomId, Formalism.L2.Pj.gfpW]))
    have h1 : u 1 = Formalism.L2.Pj.gfpW xc b := Over.OverMorphism.ext ((hu 1).trans (by
      simp [epsMul_one, spMap_ringHomId, Formalism.L2.Pj.gfpW]))
    have : (List.ofFn u).prod = Formalism.L2.Pj.gfpW xc a * Formalism.L2.Pj.gfpW xc b := by
      simp [List.ofFn_succ, h0, h1]
    rw [this] at hp
    exact Over.OverMorphism.ext hp.symm
  smul c e := by
    obtain ⟨u, hu, hp⟩ := (Formalism.L2.Pj.gfp_comb_iff hx ![e] ![c] (c • e)).2 (by simp)
    have : (List.ofFn u).prod = u 0 := by simp [List.ofFn_succ]
    rw [this, hu 0] at hp
    exact hp.symm
variable {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {U : Set (Xo.XF c)}
end Rank
section Indep
end Indep
end GlobalTheory.CompanionTheory.Ar.Flat.EigVb
namespace GlobalTheory.CompanionTheory.Ar.Flat
open EigVb
end GlobalTheory.CompanionTheory.Ar.Flat


