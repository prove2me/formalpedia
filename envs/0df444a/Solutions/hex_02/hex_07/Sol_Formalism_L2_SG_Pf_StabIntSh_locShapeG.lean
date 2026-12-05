-- Prove2me | solution 1 for Formalism.L2.SG.Pf.StabIntSh.locShapeG
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:33:26.954427+00:00
-- url     : https://prove2.me/submissions/bd680e4e-92f1-4211-8a60-5ccd4ba54852

import Mathlib
import Definitions.hex_19.hex_e7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfG
import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
import Definitions.hex_9d.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfQ
import Theorems.hex_98.hex_6e.Thm_Formalism_L2_SG_Pf_LocFacts_isUnit_localConstant
import Theorems.hex_e8.hex_73.Thm_Formalism_L2_SG_Pf_StabIntSh_intLow_iff_G
import Theorems.hex_89.hex_66.Thm_Formalism_L2_SG_Pf_StabIntSh_locEntry_iff_G
import Theorems.hex_47.hex_71.Thm_Formalism_L2_SG_Pf_StabIntSh_mem_R_split
import Theorems.hex_cc.hex_cc.Thm_Formalism_L2_SG_Pf_StabIntSh_qLocG
import Theorems.hex_49.hex_53.Thm_Formalism_L2_SG_Pf_StabShape_frFac_unit
import Theorems.hex_a3.hex_12.Thm_Formalism_L2_SG_Pf_StabShape_split_units
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open scoped Classical
open ValuativeRel NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal Formalism.MainNotions.S.LocalSplitGroups
namespace Formalism.L2.SG.Pf.StabIntSh
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (δ : ∀ p : PlF D, (D.s.atP p).Fp)
  (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (hA : ∀ q, Agree δ M q) (p : PlF D)
  (g : Loc.SplitG (M p).L) (hs : (M p).split = some g)
theorem cc_eq : cc δ p = algebraMap (D.s.atP p).Fp (D.s.atP p).Ep (γp δ p) := by
  have hE : (D.s.atP p).ιE (uP p : D.host.E) =
      algebraMap (D.s.atP p).Fp (D.s.atP p).Ep ((uP p : ℚ) : (D.s.atP p).Fp) := by
    rw [← map_ratCast (algebraMap D.host.F D.host.E), (D.s.atP p).compat, map_ratCast]
  rw [cc, hE, ← map_mul]
end Formalism.L2.SG.Pf.StabIntSh
end
end
section
noncomputable section
open scoped Classical
open ValuativeRel NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal Formalism.MainNotions.S.LocalSplitGroups
namespace Formalism.L2.SG.Pf.StabIntSh
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (δ : ∀ p : PlF D, (D.s.atP p).Fp)
  (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (hA : ∀ q, Agree δ M q) (p : PlF D)
  (g : Loc.SplitG (M p).L) (hs : (M p).split = some g)
theorem e_alg (x : (D.s.atP p).Fp) : g.e (algebraMap (D.s.atP p).Fp (D.s.atP p).Ep x) = (x, x) := by
  rw [AlgEquiv.commutes]; rfl
end Formalism.L2.SG.Pf.StabIntSh
end
end
section
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal Formalism.MainNotions.S.LocalSplitGroups
namespace Formalism.L2.SG.Pf.StabIntSh
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (δ : ∀ p : PlF D, (D.s.atP p).Fp)
  (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (hA : ∀ q, Agree δ M q) (p : PlF D)
include δ M hA
theorem cc_unit : IsUnit (cc δ p) := LocFacts.isUnit_localConstant p ⟨δ, M, hA⟩
end Formalism.L2.SG.Pf.StabIntSh
end
end
section
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal Formalism.MainNotions.S.LocalSplitGroups
namespace Formalism.L2.SG.Pf.StabIntSh
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (δ : ∀ p : PlF D, (D.s.atP p).Fp)
  (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (hA : ∀ q, Agree δ M q) (p : PlF D)
include δ M hA
theorem frFac_mul (a : Fin (D.R.rS + 1)) : frFac δ p a * cc δ p ^ (D.R.rS - a.val) = 1 := by
  unfold frFac
  exact Ring.inverse_mul_cancel _ ((cc_unit δ M hA p).pow _)
end Formalism.L2.SG.Pf.StabIntSh
end
end
section
noncomputable section
open scoped Classical
open ValuativeRel NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal Formalism.MainNotions.S.LocalSplitGroups
namespace Formalism.L2.SG.Pf.StabIntSh
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (δ : ∀ p : PlF D, (D.s.atP p).Fp)
  (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (hA : ∀ q, Agree δ M q) (p : PlF D)
  (g : Loc.SplitG (M p).L) (hs : (M p).split = some g)
include hA
theorem γp_ne : γp δ p ≠ 0 := by
  intro h0
  have hu := cc_unit δ M hA p
  rw [cc_eq, h0, map_zero] at hu
  exact not_isUnit_zero hu
end Formalism.L2.SG.Pf.StabIntSh
end
end
section
noncomputable section
open scoped Classical
open ValuativeRel NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal Formalism.MainNotions.S.LocalSplitGroups
namespace Formalism.L2.SG.Pf.StabIntSh
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (δ : ∀ p : PlF D, (D.s.atP p).Fp)
  (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (hA : ∀ q, Agree δ M q) (p : PlF D)
  (g : Loc.SplitG (M p).L) (hs : (M p).split = some g)
include hA
theorem e_frFac (a : Fin (D.R.rS + 1)) :
    g.e (frFac δ p a) = ((γp δ p ^ (D.R.rS - a.val))⁻¹, (γp δ p ^ (D.R.rS - a.val))⁻¹) := by
  have h := congrArg g.e (frFac_mul δ M hA p a)
  rw [map_mul, map_pow, cc_eq, e_alg, map_one] at h
  have hγ := pow_ne_zero (D.R.rS - a.val) (γp_ne δ M hA p)
  ext
  · have h1 := congrArg Prod.fst h
    simp only [Prod.fst_mul, Prod.pow_fst, Prod.fst_one] at h1
    exact eq_inv_of_mul_eq_one_left h1
  · have h2 := congrArg Prod.snd h
    simp only [Prod.snd_mul, Prod.pow_snd, Prod.snd_one] at h2
    exact eq_inv_of_mul_eq_one_left h2
end Formalism.L2.SG.Pf.StabIntSh
end
end
section
noncomputable section
open scoped Classical
open ValuativeRel NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal Formalism.MainNotions.S.LocalSplitGroups
namespace Formalism.L2.SG.Pf.StabIntSh
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (δ : ∀ p : PlF D, (D.s.atP p).Fp)
  (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (hA : ∀ q, Agree δ M q) (p : PlF D)
  (g : Loc.SplitG (M p).L) (hs : (M p).split = some g)
theorem ratio {F : Type*} [Field F] {γ : F} (hγ : γ ≠ 0) {m n : ℕ} (h : m ≤ n) :
    (γ ^ m)⁻¹ / (γ ^ n)⁻¹ = γ ^ (n - m) := by
  rw [inv_div_inv, pow_sub₀ γ hγ h, div_eq_mul_inv]
end Formalism.L2.SG.Pf.StabIntSh
end
end
section
noncomputable section
open scoped Classical
open ValuativeRel NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal Formalism.MainNotions.S.LocalSplitGroups
namespace Formalism.L2.SG.Pf.StabIntSh
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (δ : ∀ p : PlF D, (D.s.atP p).Fp)
  (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (hA : ∀ q, Agree δ M q) (p : PlF D)
  (g : Loc.SplitG (M p).L) (hs : (M p).split = some g)
include hA hs
theorem e_ρG_up (a b : MatR D) (i j : Fin (D.R.rS + 1)) (hji : j < i) :
    g.e (StabShape.ρG g.e (D.s.atP p).ιE (frFac δ p) a b j i) =
      (γp δ p ^ (i.val - j.val) * (g.e ((D.s.atP p).ιE (bt D b j i))).1,
        γp δ p ^ (i.val - j.val) * (g.e ((D.s.atP p).ιE (a i j))).2) := by
  simp only [StabShape.ρG, Matrix.of_apply, AlgEquiv.apply_symm_apply, e_frFac δ M hA p g, bt]
  have h1 : j.val < i.val := hji
  have h2 := i.isLt
  have hm : D.R.rS - i.val ≤ D.R.rS - j.val := by omega
  have hk : D.R.rS - j.val - (D.R.rS - i.val) = i.val - j.val := by omega
  rw [← hk, ← ratio (γp_ne δ M hA p) hm]
  ext <;> simp only <;> ring
end Formalism.L2.SG.Pf.StabIntSh
end
end
section
noncomputable section
open scoped Classical
namespace Formalism.L2.SG.Pf.StabShape
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups
section Record
open Formalism.L2.SG.PairVal Formalism.L2.SG.CntLocal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (δ : ∀ p : PlF D, (D.s.atP p).Fp)
  (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
variable (u u' : D.what₂.Word)
theorem ρOf_diag {p : PlF D} (hA : Agree δ M p) (a b : MatR D) (ha : IsLoUni a) (hb : IsUpUni b) (i) :
    ρOf δ M p a b i i = 1 := by
  cases h : (M p).split with
  | none =>
    simp only [ρOf, h, ρL, Matrix.of_apply, (hb i i).2 rfl, mul_one]
    rw [← pow_add, ← two_mul, pow_mul]
    simp only [neg_one_sq, one_pow, map_one, mul_one]
    exact Ring.inverse_mul_cancel _ (frFac_unit δ M hA i)
  | some g =>
    simp only [ρOf, h, ρG, Matrix.of_apply, (ha i i).2 rfl, (hb i i).2 rfl]
    apply g.e.injective
    have := split_units δ M hA g i
    simp [div_self this.1, ← pow_add, ← two_mul, pow_mul]
end Record
end Formalism.L2.SG.Pf.StabShape
end
end
section
noncomputable section
open scoped Classical
open ValuativeRel NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal Formalism.MainNotions.S.LocalSplitGroups
namespace Formalism.L2.SG.Pf.StabIntSh
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (δ : ∀ p : PlF D, (D.s.atP p).Fp)
  (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (hA : ∀ q, Agree δ M q) (p : PlF D)
  (g : Loc.SplitG (M p).L) (hs : (M p).split = some g)
include hA hs
theorem intUp_iff_G {a b : MatR D} (ha : IsLoUni a) (hb : IsUpUni b) :
    Formalism.MainNotions.S.TieN.IntUp (M p) (StabShape.ρOf δ M p a b) ↔
      ∀ i j : Fin (D.R.rS + 1), j < i →
        γp δ p ^ (i.val - j.val) * (g.e ((D.s.atP p).ιE (bt D b j i))).1 ∈ 𝒪[(D.s.atP p).Fp] ∧
        γp δ p ^ (i.val - j.val) * (g.e ((D.s.atP p).ιE (a i j))).2 ∈ 𝒪[(D.s.atP p).Fp] ∧
        ∃ t ∈ 𝒪[(D.s.atP p).Fp], γp δ p ^ (i.val - j.val) * (g.e ((D.s.atP p).ιE (bt D b j i))).1 -
          γp δ p ^ (i.val - j.val) * (g.e ((D.s.atP p).ιE (a i j))).2 = (g.q : (D.s.atP p).Fp) * t := by
  have hr : StabShape.ρOf δ M p a b = StabShape.ρG g.e (D.s.atP p).ιE (frFac δ p) a b := by
    simp only [StabShape.ρOf, hs]
  constructor
  · intro h i j hji
    have := (mem_R_split M p g hs _).1 (h.2.2 j i)
    rw [hr, e_ρG_up δ M hA p g hs a b i j hji] at this
    exact this
  · intro h
    refine ⟨StabShape.ρOf_diag δ M (hA p) a b ha hb, fun i j hji => ?_, fun i j => ?_⟩
    · rw [hr]; simp [StabShape.ρG, (hb i j).1 hji, (ha j i).1 hji]
    · rcases lt_trichotomy i j with hij | rfl | hji
      · rw [mem_R_split M p g hs, hr, e_ρG_up δ M hA p g hs a b j i hij]; exact h j i hij
      · rw [StabShape.ρOf_diag δ M (hA p) a b ha hb]; exact Subring.one_mem _
      · rw [hr]; simp [StabShape.ρG, (hb i j).1 hji, (ha j i).1 hji, ← Prod.zero_eq_mk]
end Formalism.L2.SG.Pf.StabIntSh
end
end
section
noncomputable section
open scoped Classical
open ValuativeRel NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal Formalism.MainNotions.S.LocalSplitGroups
namespace Formalism.L2.SG.Pf.StabIntSh
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (δ : ∀ p : PlF D, (D.s.atP p).Fp)
  (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (hA : ∀ q, Agree δ M q) (p : PlF D)
  (g : Loc.SplitG (M p).L) (hs : (M p).split = some g)
theorem locShapeG_of (hQ : QLocG D) : LocShapeG D := by
  intro δ M p hA hsome a b ha hb
  obtain ⟨g, hs⟩ := Option.isSome_iff_exists.1 hsome
  rw [intLow_iff_G δ M hA p g hs ha hb, intUp_iff_G δ M hA p g hs ha hb]
  constructor
  · rintro ⟨h1, h2⟩ i j hji
    obtain ⟨x1, v1, t1, ht1, e1⟩ := h1 i j hji
    obtain ⟨u2, y2, t2, ht2, e2⟩ := h2 i j hji
    refine (locEntry_iff_G δ M hA p g hs hQ a b i j hji).2
      ⟨⟨x1, y2⟩, ⟨u2, v1⟩, ⟨t1, ht1, by rw [mul_sub]; exact e1⟩, ⟨-t2, neg_mem ht2, ?_⟩⟩
    rw [mul_sub, mul_neg, ← e2]; ring
  · intro h
    refine ⟨fun i j hji => ?_, fun i j hji => ?_⟩
    · obtain ⟨⟨x1, -⟩, ⟨-, v1⟩, ⟨t1, ht1, e1⟩, -⟩ := (locEntry_iff_G δ M hA p g hs hQ a b i j hji).1 (h i j hji)
      exact ⟨x1, v1, t1, ht1, by rw [← mul_sub]; exact e1⟩
    · obtain ⟨⟨-, y1⟩, ⟨u1, -⟩, -, ⟨t2, ht2, e2⟩⟩ := (locEntry_iff_G δ M hA p g hs hQ a b i j hji).1 (h i j hji)
      refine ⟨u1, y1, -t2, neg_mem ht2, ?_⟩
      rw [mul_neg, ← e2]; ring
end Formalism.L2.SG.Pf.StabIntSh
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open ValuativeRel NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal Formalism.MainNotions.S.LocalSplitGroups
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.StabIntSh
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (δ : ∀ p : PlF D, (D.s.atP p).Fp)
  (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep) (hA : ∀ q, Agree δ M q) (p : PlF D)
theorem solution : LocShapeG D := by
  exact locShapeG_of qLocG
