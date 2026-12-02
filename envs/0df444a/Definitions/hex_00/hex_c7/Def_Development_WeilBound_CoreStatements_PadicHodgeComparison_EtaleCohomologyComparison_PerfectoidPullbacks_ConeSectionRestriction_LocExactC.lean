-- Prove2me | Definitions.hex_00.hex_c7.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_LocExactC
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_LocExactC
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T12:06:16.210842+00:00
-- url     : https://prove2.me/theorems/00c7d771-2b50-5901-8786-c9167d8c7d7e
-- title:
--   Loc Exact C
-- statement:
--   Definitions and structural lemmas for Loc Exact C, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/PerfectoidPullbacks/ConeSectionRestriction/LocExactC.lean

import Mathlib
import Definitions.hex_90.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_ConeSite
import Definitions.hex_46.hex_c6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_LocExactA
import Definitions.hex_6e.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeCocycleClassIndependent
import Theorems.hex_14.hex_00.Thm_CrystallineSemistableComparison_Pb_LX_liftA_spec
import Theorems.hex_10.hex_e2.Thm_CrystallineSemistableComparison_Pb_LX_liftA_yx_isUnit
import Theorems.hex_34.hex_49.Thm_GlobalTheory_CompanionTheory_ConeZcls_exists_unit_lift
import Theorems.hex_70.hex_ae.Thm_GlobalTheory_CompanionTheory_ConeZcls_pt_map
import Theorems.hex_4a.hex_ab.Thm_GlobalTheory_CompanionTheory_ConeZcls_ub_isUnit
import Theorems.hex_46.hex_63.Thm_GlobalTheory_CompanionTheory_ConeZcls_ub_mul
import Theorems.hex_7b.hex_42.Thm_GlobalTheory_CompanionTheory_ConeZcls_ub_nat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CompanionTheory.ConeZcls (ub ub_mul ub_nat ub_isUnit exists_unit_lift pt_map)
namespace CrystallineSemistableComparison.Pb.LX
attribute [local instance] MvPolynomial.gradedAlgebra
section Pts
variable {K : Type} [Field K] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)}
theorem inU_inf_right {V W : X.Opens} {T : Thick (smFun X q)} (h : InU (V ⊓ W) T) : InU W T :=
  inU_mono q inf_le_right h
end Pts
variable {K : Type} [Field K] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)} {N : ℕ}
  (i : X ⟶ PSpace K N) {m e : ℕ} (y : Fin m → MvPolynomial (Fin (N + 1)) K) (hy : ∀ k, (y k).IsHomogeneous e) (s : ℕ)
theorem wK_wch {k : Fin m} {T : Thick (smFun X q)} (h : wK q i y s k T) : ∃ j, InU (wch i j) T := by
  obtain ⟨-, V, ⟨j, rfl⟩, hV⟩ := h
  exact ⟨j, inU_inf_right hV⟩
theorem wU_wch {T : Thick (smFun X q)} (h : wU q i y s T) : ∃ j, InU (wch i j) T := by
  obtain ⟨k, hk⟩ := h
  exact wK_wch i y s hk
def lj (T : Thick (smFun X q)) (j : Fin (N + 1)) (h : InU (wch i j) T) : ChartR K N j →+* T.B ⧸ T.J :=
  liftA (pt T ≫ i) (X_mem K N j) one_pos h
theorem lj_spec (T : Thick (smFun X q)) (j : Fin (N + 1)) (h : InU (wch i j) T) :
    pt T ≫ i = Spec.map (CommRingCat.ofHom (lj i T j h)) ≫ chart K N j :=
  (liftA_spec (pt T ≫ i) (X_mem K N j) one_pos h).symm
def az (T : Thick (smFun X q)) (j : Fin (N + 1)) (h : InU (wch i j) T) :
    Spec (CommRingCat.of (T.B ⧸ T.J)) ⟶ pullback i (chart K N j) :=
  pullback.lift (pt T) (Spec.map (CommRingCat.ofHom (lj i T j h))) (lj_spec i T j h)
section O1
variable {D : E.LineData X}
def sO (hD : IsTautologicalLineAt D N i) (j : Fin (N + 1)) : pullback i (chart K N j) ⟶ D.Y := hD.2.choose j
theorem sO_f (hD : IsTautologicalLineAt D N i) (j : Fin (N + 1)) : sO i hD j ≫ D.f = pullback.fst _ _ :=
  hD.2.choose_spec.choose j
theorem az_f (hD : IsTautologicalLineAt D N i) (T : Thick (smFun X q)) (j : Fin (N + 1)) (h : InU (wch i j) T) :
    (az i T j h ≫ sO i hD j) ≫ D.f = pt T := by
  rw [Category.assoc, sO_f]
  exact pullback.lift_fst _ _ _
def jc (c : (wU q i y s).FullSubcategory) : Fin (N + 1) := (wU_wch i y s c.property).choose
theorem hjc (c : (wU q i y s).FullSubcategory) : InU (wch i (jc i y s c)) c.obj := (wU_wch i y s c.property).choose_spec
def AU (hD : IsTautologicalLineAt D N i) (Λ : CLiftK (wU q i y s).ι D) (c : (wU q i y s).FullSubcategory) : (c.obj.B ⧸ c.obj.J)ˣ :=
  Units.map (Scheme.ΓSpecIso (CommRingCat.of (c.obj.B ⧸ c.obj.J))).hom.hom.toMonoidHom
    (D.u (az i c.obj (jc i y s c) (hjc i y s c) ≫ sO i hD (jc i y s c)) (Λ.p c) ((az_f i hD _ _ _).trans (Λ.hp c).symm))
def μ (hD : IsTautologicalLineAt D N i) (Λ : CLiftK (wU q i y s).ι D) (k : Fin m) (c : (wU q i y s).FullSubcategory) : c.obj.B ⧸ c.obj.J :=
  lj i c.obj (jc i y s c) (hjc i y s c) (yx y hy (jc i y s c) k) *
    (((AU i y s hD Λ c)⁻¹ ^ e : (c.obj.B ⧸ c.obj.J)ˣ) : c.obj.B ⧸ c.obj.J)
theorem μ_isUnit (hD : IsTautologicalLineAt D N i) (Λ : CLiftK (wU q i y s).ι D) (k : Fin m) (c : (wU q i y s).FullSubcategory)
    (hk : InU (uy i y k) c.obj) : IsUnit (μ i y hy s hD Λ k c) :=
  (liftA_yx_isUnit (pt c.obj ≫ i) y hy _ k (hjc i y s c) hk).mul (Units.isUnit _)
def vv (hD : IsTautologicalLineAt D N i) (Λ : CLiftK (wU q i y s).ι D) (k : Fin m) (c : (wU q i y s).FullSubcategory)
    (hk : InU (uy i y k) c.obj) : c.obj.Bˣ :=
  (exists_unit_lift c.obj _ (μ_isUnit i y hy s hD Λ k c hk)).choose
end O1
section E
variable {D : E.LineData X}
end E
end CrystallineSemistableComparison.Pb.LX


