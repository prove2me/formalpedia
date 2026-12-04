-- Prove2me | Definitions.hex_e3.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsIsLocallyFreeDataUnique
-- name    : Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsIsLocallyFreeDataUnique
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T11:06:25.826903+00:00
-- url     : https://prove2.me/theorems/e3c7f7ab-e631-5a55-89ed-aa3c13016681
-- title:
--   Exists Is Locally Free Data Unique
-- statement:
--   Definitions and structural lemmas for Exists Is Locally Free Data Unique, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AbelianSchemeLaws/ExistsIsLocallyFreeDataUnique.lean

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_35.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsIsGenOfUniqueFactorizationMonoid
import Definitions.hex_5f.hex_72.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_BijectiveToPushforwardComp
import Definitions.hex_cc.hex_23.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TwistingSheafQuasicoherentLocallyFree
import Theorems.hex_e5.hex_94.Thm_GlobalTheory_AbLaw_triv_trivLB
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_02.hex_11.Thm_GlobalTheory_LB_SheafModel_not_exists_gen
import Theorems.hex_81.hex_27.Thm_GlobalTheory_LB_existsUnique_gen_of_iso
import Theorems.hex_ce.hex_dd.Thm_GlobalTheory_LB_exists_isGen_iff_nonempty_iso
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_db.hex_b7.Thm_GlobalTheory_LB_subsingleton_pic_iff
import Theorems.hex_0d.hex_67.Thm_GlobalTheory_ProjSpace_O1_isLB
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply


set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
noncomputable section
namespace GlobalTheory.AbLaw
open GlobalTheory.LB
variable {X X' : Scheme.{0}}
abbrev lbSheaf (M : LB X) : X.Modules := toMod M
namespace lbSheaf
variable {M M' : LB X} {V W : X.Opens}
variable (M V) in

def sectionsEquiv : Γ(lbSheaf M, V) ≃ₗ[Γ(X, V)] SecOn M V := LinearEquiv.refl _ _
@[simp] theorem sectionsEquiv_apply (s : Γ(lbSheaf M, V)) : sectionsEquiv M V s = s := rfl
def chartIso (hM : M.IsLB) (i : M.ι) :
    unitMod (M.U i).toScheme ≅ (lbSheaf M).restrict (M.U i).ι :=
  GlobalTheory.LB.chartIso hM i
theorem exists_restrict_iso (hM : M.IsLB) (x : X) :
    ∃ (U : X.Opens) (_ : x ∈ U), Nonempty (unitMod U.toScheme ≅ (lbSheaf M).restrict U.ι) := by
  have hx : x ∈ ⨆ i, M.U i := by rw [hM.cover]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 hx
  exact ⟨M.U i, hi, ⟨GlobalTheory.LB.chartIso hM i⟩⟩
def isoOfGen (hM : M.IsLB) (hM' : M'.IsLB) (w : LB.Gen (LB.div M' M)) (hw : w.IsGen) :
    lbSheaf M ≅ lbSheaf M' := GlobalTheory.LB.isoOfGen hM hM' w hw
theorem existsUnique_gen (hM : M.IsLB) (hM' : M'.IsLB) (φ : lbSheaf M ≅ lbSheaf M') :
    ∃! w : LB.Gen (LB.div M' M), ∃ hw : w.IsGen, isoOfGen hM hM' w hw = φ :=
  existsUnique_gen_of_iso hM hM' φ
def genEquivIso (hM : M.IsLB) (hM' : M'.IsLB) :
    {w : LB.Gen (LB.div M' M) // w.IsGen} ≃ (lbSheaf M ≅ lbSheaf M') :=
  Equiv.ofBijective (fun w => isoOfGen hM hM' w.1 w.2)
    ⟨fun w w' h => Subtype.ext ((existsUnique_gen hM hM' _).unique ⟨w.2, h⟩ ⟨w'.2, rfl⟩),
      fun φ => let ⟨w, ⟨hw, h⟩, _⟩ := existsUnique_gen hM hM' φ; ⟨⟨w, hw⟩, h⟩⟩
def secEquivHom (hM : M.IsLB) (hM' : M'.IsLB) :
    LB.Sec (LB.div M' M) ≃ (lbSheaf M ⟶ lbSheaf M') := homEquiv hM hM'
def unitIso (hM : M.IsLB) (t : LB.Gen M) (ht : t.IsGen) :
    unitMod X ≅ lbSheaf M := GlobalTheory.LB.unitIso hM t ht
theorem triv_iff (hM : M.IsLB) :
    Triv M ↔ Nonempty (lbSheaf M ≅ unitMod X) :=
  (exists_isGen_iff_nonempty_iso hM).trans ⟨fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ => ⟨e.symm⟩⟩
def pullbackIso (hM : M.IsLB) (π : X' ⟶ X) :
    (Scheme.Modules.pullback π).obj (lbSheaf M) ≅ lbSheaf (M.pull π) := GlobalTheory.LB.pullbackIso hM π
end lbSheaf
example (X : Scheme.{0}) : Nonempty (lbSheaf (Inh.trivLB X) ≅ unitMod X) :=
  (lbSheaf.triv_iff (Inh.trivLB_isLB X)).1 (triv_trivLB X)
example : Nontrivial Γ(lbSheaf (Inh.trivLB (Spec (CommRingCat.of ℚ))), ⊤) :=
  (secOnRTrivEquiv (𝟙 (Spec (CommRingCat.of ℚ))) rfl).toEquiv.symm.nontrivial
example {U₀ U₁ : X.Opens} (h : U₀ ⊔ U₁ = ⊤) (a : Γ(X, U₀)ˣ) :
    ∃ e : unitMod X ≅ lbSheaf (twoChart U₀ U₁ (res inf_le_left a)),
      coord (e.hom.app ⊤ (1 : Γ(X, ⊤))) true = rs X (inf_le_right : ⊤ ⊓ U₀ ≤ U₀) a.val :=
  ⟨lbSheaf.unitIso (twoChart_isLB h _) _ (twoChart_isGen _ a 1 (by rw [map_one, _root_.mul_one])),
    (congrArg (· * rs X (inf_le_right : ⊤ ⊓ U₀ ≤ U₀) a.val)
      (map_one (rs X (inf_le_left : ⊤ ⊓ U₀ ≤ ⊤)))).trans (_root_.one_mul _)⟩
example (R : Type) [CommRing R] [Nontrivial (CommRing.Pic R)] :
    ∃ M : LB (Spec (CommRingCat.of R)), M.IsLB ∧ IsEmpty (lbSheaf M ≅ unitMod _) := by
  by_contra! h
  exact not_subsingleton (CommRing.Pic R)
    ((subsingleton_pic_iff R).2 fun M hM => (lbSheaf.triv_iff hM).2 (h M hM))
example : (∀ x, ∃ (U : (Geo.Tor.PSpace ℤ 1).Opens) (_ : x ∈ U),
      Nonempty (unitMod U.toScheme ≅ (lbSheaf (GlobalTheory.ProjSpace.O1 ℤ 1)).restrict U.ι)) ∧
    ¬ Nonempty (lbSheaf (GlobalTheory.ProjSpace.O1 ℤ 1) ≅ unitMod _) :=
  ⟨lbSheaf.exists_restrict_iso (GlobalTheory.ProjSpace.O1_isLB ℤ 1), fun h =>
    SheafModel.not_exists_gen ℤ ((lbSheaf.triv_iff (GlobalTheory.ProjSpace.O1_isLB ℤ 1)).2 h)⟩
end GlobalTheory.AbLaw


