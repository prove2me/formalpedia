-- Prove2me | Definitions.hex_a2.hex_0b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_DlogClassExistsUnique
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_DlogClassExistsUnique
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T06:34:48.445571+00:00
-- url     : https://prove2.me/theorems/a20b82a1-e23c-515c-a976-00b6991fed8f
-- title:
--   Dlog Class Exists Unique
-- statement:
--   Definitions and structural lemmas for Dlog Class Exists Unique, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/DlogClassExistsUnique.lean

import Mathlib
import Definitions.hex_f1.hex_9c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_ClsZeroOfRep
import Definitions.hex_89.hex_94.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_RSubOneMem
import Definitions.hex_4f.hex_ee.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_PowKPull
import Definitions.hex_89.hex_c2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_IsFirstChernDeRhamUnique
import Definitions.hex_7b.hex_57.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_KIsoPf
import Definitions.hex_77.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HodgeFiltrationViaTruncation
import Definitions.hex_b8.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeCocycleClosed
import Definitions.hex_6e.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeCocycleClassIndependent
import Definitions.hex_e9.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsConeLift
import Definitions.hex_0a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalProjectiveModel
import Theorems.hex_20.hex_ae.Thm_CrystallineSemistableComparison_B_ClD_e1
import Theorems.hex_da.hex_fc.Thm_CrystallineSemistableComparison_B_ClD_e2
import Theorems.hex_c8.hex_99.Thm_CrystallineSemistableComparison_B_ClD_hi
import Theorems.hex_93.hex_e6.Thm_CrystallineSemistableComparison_B_ClD_res
import Theorems.hex_25.hex_83.Thm_CrystallineSemistableComparison_Pb_dpow_mem_pdP
import Theorems.hex_38.hex_d3.Thm_CrystallineSemistableComparison_Pb_r_sub_one_mem
import Theorems.hex_9b.hex_35.Thm_GlobalTheory_CompanionTheory_AlmostFinite_BS_ext
import Theorems.hex_51.hex_36.Thm_GlobalTheory_CompanionTheory_ChartAlg_dividedPowerFiltration_mul
import Theorems.hex_c7.hex_e8.Thm_GlobalTheory_CompanionTheory_ChartAlg_dpow_mem_pdP
import Theorems.hex_58.hex_ca.Thm_GlobalTheory_CompanionTheory_ConeLocal_DlogApprox_mul2
import Theorems.hex_3b.hex_a8.Thm_GlobalTheory_CompanionTheory_ConeTopChart_key
import Theorems.hex_48.hex_6f.Thm_GlobalTheory_CompanionTheory_ConeZcoc_map_id_unit
import Theorems.hex_19.hex_8d.Thm_GlobalTheory_CompanionTheory_ConeZcoc_mem_J
import Theorems.hex_aa.hex_08.Thm_GlobalTheory_CompanionTheory_ConeZcoc_rr_coboundary
import Theorems.hex_05.hex_22.Thm_GlobalTheory_CompanionTheory_CupdR_dividedPowerFiltration_mul
import Theorems.hex_e1.hex_46.Thm_GlobalTheory_CompanionTheory_DPFil_dpow_mem_pdP
import Theorems.hex_54.hex_84.Thm_GlobalTheory_CompanionTheory_GeoAlgInd_val_mul
import Theorems.hex_19.hex_8f.Thm_GlobalTheory_Conormal_map_id
import Theorems.hex_0a.hex_bb.Thm_GlobalTheory_DeRham_IsLieImage_sub_mem
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_88.hex_49.Thm_P2M_UpperTheory_Reformulated_B_Yra8_main__17d1e40a08c0
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SheafLES.map_id


set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
namespace CrystallineSemistableComparison.HT
open Pb
open GlobalTheory.CatH (face toLast)
namespace DlogClassConstruction
theorem mem1 {B : Type} [CommRing B] {J : Ideal B} (δ : DividedPowers J) {x : B} (hx : x ∈ J) : x ∈ pdP δ 1 := by
  have := dpow_mem_pdP δ 1 hx
  rwa [δ.dpow_one hx] at this
theorem mul2 {B : Type} [CommRing B] {J : Ideal B} (δ : DividedPowers J) {x y : B} (hx : x ∈ J) (hy : y ∈ J) : x * y ∈ pdP δ 2 :=
  dividedPowerFiltration_mul δ 1 1 (mem1 δ hx) (mem1 δ hy)
theorem four {B : Type} [CommRing B] {J : Ideal B} (δ : DividedPowers J) {a b c d : B} (ha : a - 1 ∈ J) (hb : b - 1 ∈ J)
    (hc : c - 1 ∈ J) (hd : d - 1 ∈ J) (h : a * b = c * d) : (c - 1) - (b - 1) + (d - 1) - (a - 1) ∈ pdP δ 2 := by
  have := sub_mem (mul2 δ ha hb) (mul2 δ hc hd)
  convert this using 1
  linear_combination (-1 : B) * h
variable {K : Type} [Field K] [CharZero K] {X : Scheme.{0}} {q : X ⟶ Spec (CommRingCat.of K)}
  {C : Type 1} [Category.{0} C] {g : C ⥤ Thick (smFun X q)} {D : E.LineData X}
abbrev Fg (g : C ⥤ Thick (smFun X q)) (r : ℤ) : IdF (g ⋙ thA (smFun X q)) := (thFil (smFun X q) r).res g
abbrev zz (Λ : CLiftK g D) : ∀ σ : ComposableArrows C 2, (g ⋙ thA (smFun X q)).obj (σ.obj (Fin.last 2)) :=
  fun σ => ((Λ.r σ : (g.obj (σ.obj (Fin.last 2))).B) - 1 : (g.obj (σ.obj (Fin.last 2))).B)
def fz (Λ : CLiftK g D) : CH.Cn (sq (Fg g ((1 : ℕ) : ℤ)) (Fg g (((1 : ℕ) : ℤ) + 1))) 2 :=
  fun σ => sqMk _ _ (zz Λ σ) (mem1 (g.obj (σ.obj (Fin.last 2))).δ (r_sub_one_mem Λ σ))
theorem fz_coc (Λ : CLiftK g D) : CH.d _ 2 (fz Λ) = 0 := by
  funext τ
  have m0 := GlobalTheory.CompanionTheory.ConeZcoc.mem_J Λ (face 0 τ) (toLast 0 τ)
  have m1 := GlobalTheory.CompanionTheory.ConeZcoc.mem_J Λ (face 1 τ) (toLast 1 τ)
  have m2 := GlobalTheory.CompanionTheory.ConeZcoc.mem_J Λ (face 2 τ) (toLast 2 τ)
  have m3 := GlobalTheory.CompanionTheory.ConeZcoc.mem_J Λ (face 3 τ) (toLast 3 τ)
  have e0 : Units.map (g.map (toLast 0 τ)).φ.toMonoidHom (Λ.r (face 0 τ)) = Λ.r (face 0 τ) :=
    GlobalTheory.CompanionTheory.ConeZcoc.map_id_unit (g := g) (c := τ.obj (Fin.last 3)) (toLast 0 τ) (τ.map_id _) _
  have e1 : Units.map (g.map (toLast 1 τ)).φ.toMonoidHom (Λ.r (face 1 τ)) = Λ.r (face 1 τ) :=
    GlobalTheory.CompanionTheory.ConeZcoc.map_id_unit (g := g) (c := τ.obj (Fin.last 3)) (toLast 1 τ) (τ.map_id _) _
  have e2 : Units.map (g.map (toLast 2 τ)).φ.toMonoidHom (Λ.r (face 2 τ)) = Λ.r (face 2 τ) :=
    GlobalTheory.CompanionTheory.ConeZcoc.map_id_unit (g := g) (c := τ.obj (Fin.last 3)) (toLast 2 τ) (τ.map_id _) _
  have key : Units.map (g.map (toLast 3 τ)).φ.toMonoidHom (Λ.r (face 3 τ)) *
      Units.map (g.map (toLast 1 τ)).φ.toMonoidHom (Λ.r (face 1 τ)) =
      Units.map (g.map (toLast 0 τ)).φ.toMonoidHom (Λ.r (face 0 τ)) *
      Units.map (g.map (toLast 2 τ)).φ.toMonoidHom (Λ.r (face 2 τ)) := by
    rw [e0, e1, e2]
    exact GlobalTheory.CompanionTheory.ConeZcoc.rr_coboundary Λ (τ.map' 0 1) (τ.map' 1 2) (τ.map' 2 3) (τ.map' 0 2) (τ.map' 1 3) (τ.map' 0 3)
      (τ.map'_comp 0 1 2) (τ.map'_comp 1 2 3)
  have hval := congrArg (Units.val) key
  rw [Units.val_mul, Units.val_mul] at hval
  have p := four (g.obj (τ.obj (Fin.last 3))).δ m3 m1 m0 m2 hval
  have hi : ∀ i : Fin 4, ((sq (Fg g ((1 : ℕ) : ℤ)) (Fg g (((1 : ℕ) : ℤ) + 1))).map (toLast i τ)).hom (fz Λ (face i τ)) =
      sqMk (Fg g ((1 : ℕ) : ℤ)) (Fg g (((1 : ℕ) : ℤ) + 1)) (T := τ.obj (Fin.last 3))
        (((Units.map (g.map (toLast i τ)).φ.toMonoidHom (Λ.r (face i τ)) : (g.obj (τ.obj (Fin.last 3))).Bˣ) :
          (g.obj (τ.obj (Fin.last 3))).B) - 1 : (g.obj (τ.obj (Fin.last 3))).B)
        (mem1 (g.obj (τ.obj (Fin.last 3))).δ (GlobalTheory.CompanionTheory.ConeZcoc.mem_J Λ (face i τ) (toLast i τ))) := fun i =>
    Subtype.ext (congrArg (Ideal.Quotient.mk _) (by
      change (g.map (toLast i τ)).φ (_ - 1) = _
      rw [map_sub, map_one]; rfl))
  change ∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) • ((sq (Fg g ((1 : ℕ) : ℤ)) (Fg g (((1 : ℕ) : ℤ) + 1))).map (toLast i τ)).hom
    (fz Λ (face i τ)) = 0
  rw [Fin.sum_univ_four, hi, hi, hi, hi]
  have fin : ∀ {M : Type} [AddCommGroup M] (a b c d : M), a - b + c - d = 0 →
      (-1 : ℤ) ^ ((0 : Fin 4) : ℕ) • a + (-1 : ℤ) ^ ((1 : Fin 4) : ℕ) • b + (-1 : ℤ) ^ ((2 : Fin 4) : ℕ) • c +
        (-1 : ℤ) ^ ((3 : Fin 4) : ℕ) • d = 0 := by
    intro M _ a b c d h
    change (-1 : ℤ) ^ 0 • a + (-1 : ℤ) ^ 1 • b + (-1 : ℤ) ^ 2 • c + (-1 : ℤ) ^ 3 • d = 0
    rw [← h]
    norm_num
    abel
  exact fin _ _ _ _ (Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.2 p))
def cz (Λ : CLiftK g D) : CH.H (sq (Fg g ((1 : ℕ) : ℤ)) (Fg g (((1 : ℕ) : ℤ) + 1))) 2 := (CH.cx _).cls (fz Λ) (fz_coc Λ)
variable (q)
abbrev Q0 (𝒱 : Set X.Opens) : ObjectProperty (Thick (smFun X q)) :=
  St (γ := dividedPowersBot K) (p := 0) (q := q) (κ := Ideal.Quotient.mk ⊥) ⊤ 𝒱
end DlogClassConstruction
open DlogClassConstruction
end CrystallineSemistableComparison.HT


