-- Prove2me | solution 1 for GlobalTheory.ZJ.GenericTorus.GraphRep.isIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T21:35:10.866519+00:00
-- url     : https://prove2.me/submissions/39fac448-41b6-48c5-9c84-78037765d1c3

import Mathlib
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_c5.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfTorusBased
import Definitions.hex_fd.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsIsoGenericOfDenseFibres
import Definitions.hex_f9.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PullPullAndSplitPull
import Definitions.hex_1b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorusCutByInvariantRatiosField
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_b8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSplitTorusKernelGenericFibre
import Theorems.hex_45.hex_d0.Thm_GlobalTheory_ZJ_GenericTorus_Rel_unique
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_7f.hex_54.Thm_GlobalTheory_UU_TorusCompat_unique
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
noncomputable section
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.GenericTorus
open GlobalTheory.ZJ.SplitPull
variable {S : Scheme.{0}} {H : Over S} [GrpObj H] (C : Charts H.left) {d : ℕ} (a : {i // C.wt i = C.c₀})
  (j : Fin d → C.I)
variable {C a j}
variable {K₀ K₁ : Over S} {κ : K₀ ⟶ H} {p : K₁ ⟶ K₀} {u : K₁ ⟶ splitTorus S (Fin d → ℤ)}
namespace GlobalTheory.ZJ.GenericTorus
namespace GraphRep
theorem _root_.solution {c : Fin d → C.Cl} (hb : C.Based c a j) (hr : GraphRep C a j κ p u)
    {i : splitTorus S (Fin d → ℤ) ⟶ H} (hi : C.KerIs a j i) : IsIso p ∧ IsIso u := by
  obtain ⟨mκ, hκ, hj, hp⟩ := hr
  obtain ⟨mi, hi, hi'⟩ := hi
  have rel : ∀ (Y : Over S) (m : Y ⟶ K₁), Rel C a j ((m ≫ p) ≫ κ) (m ≫ u) :=
    fun Y m => (hp Y _ _).2 ⟨m, rfl, rfl⟩
  have fac : ∀ (Y : Over S) (m : Y ⟶ K₁), (m ≫ p) ≫ κ = (m ≫ u) ≫ i := by
    intro Y m
    have hk := (hκ Y _).2 ⟨m ≫ p, rfl⟩
    obtain ⟨t, ht⟩ := (hi Y _).1 hk
    have h1 : Rel C a j ((m ≫ p) ≫ κ) t := by rw [ht]; exact hi' Y t
    rw [ht, Rel.unique hb hk h1 (rel Y m)]
  constructor
  · refine isIso_of_yoneda_map_bijective _ fun Y => ⟨fun m m' e => hj Y m m' e ?_, fun l => ?_⟩
    · rw [← cancel_mono i, ← fac, ← fac]
      exact congrArg (· ≫ κ) e
    · obtain ⟨t, ht⟩ := (hi Y _).1 ((hκ Y _).2 ⟨l, rfl⟩)
      obtain ⟨m, hm, -⟩ := (hp Y l t).1 (by rw [ht]; exact hi' Y t)
      exact ⟨m, hm⟩
  · refine isIso_of_yoneda_map_bijective _ fun Y => ⟨fun m m' e => hj Y m m' ?_ e, fun t => ?_⟩
    · rw [← cancel_mono κ, fac, fac]
      exact congrArg (· ≫ i) e
    · obtain ⟨l, hl⟩ := (hκ Y _).1 ((hi Y _).2 ⟨t, rfl⟩)
      obtain ⟨m, -, hm⟩ := (hp Y l t).1 (by rw [← hl]; exact hi' Y t)
      exact ⟨m, hm⟩
end GraphRep
end GlobalTheory.ZJ.GenericTorus
