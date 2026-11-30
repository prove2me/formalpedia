-- Prove2me | Definitions.hex_d6.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LineBundleRootFromRelations
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LineBundleRootFromRelations
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T12:00:46.89374+00:00
-- url     : https://prove2.me/theorems/d63bb2fa-743f-4943-bac7-3463aeedfb71
-- title:
--   Line Bundle Root From Relations
-- statement:
--   Definitions and structural lemmas for Line Bundle Root From Relations, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LineBundleRootFromRelations.lean

import Mathlib
import Definitions.hex_73.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonzeroLocusSecMonoConst
import Theorems.hex_8e.hex_3f.Thm_GlobalTheory_AbLaw_isLB_pw
import Theorems.hex_1e.hex_97.Thm_GlobalTheory_Cartier_IsRegularFn_mul_right_cancel
import Theorems.hex_35.hex_2e.Thm_GlobalTheory_Cartier_SecMaps_nonzeroLocus_eq
import Theorems.hex_da.hex_41.Thm_GlobalTheory_Cartier_nonzeroLocus_secPull
import Theorems.hex_cd.hex_1c.Thm_GlobalTheory_CompanionTheory_FormalAlg_nonzeroLocus_secMono_const
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero


set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.FormalAlg
abbrev wordSet {k : ℕ} {τ : Type} (w : Fin k → τ) : Multiset τ := Finset.univ.val.map w
theorem wordSet_update_add {k : ℕ} {τ : Type} (f : Fin k → τ) (l : Fin k) (a : τ) :
    wordSet (Function.update f l a) + {f l} = wordSet f + {a} := by
  have key : ∀ g : Fin k → τ, wordSet g = g l ::ₘ ((Finset.univ.erase l).val.map g) := by
    intro g
    rw [← Multiset.map_cons, Finset.erase_val, Multiset.cons_erase (Finset.mem_univ_val l)]
  have e : (Finset.univ.erase l).val.map (Function.update f l a) = (Finset.univ.erase l).val.map f :=
    Multiset.map_congr rfl fun x hx => Function.update_of_ne (Finset.ne_of_mem_erase (show x ∈ Finset.univ.erase l from hx)) _ _
  rw [key, key f, Function.update_self, e, ← Multiset.singleton_add, ← Multiset.singleton_add (f l)]
  abel
theorem wordSet_update_rel {k : ℕ} {τ : Type} (f g : Fin k → τ) (l l' : Fin k) (a : τ) (h : f l = g l') :
    wordSet f + wordSet (Function.update g l' a) = wordSet (Function.update f l a) + wordSet g := by
  refine add_right_cancel (b := ({f l} : Multiset τ)) ?_
  have e₁ := wordSet_update_add f l a
  have e₂ := wordSet_update_add g l' a
  rw [← h] at e₂
  calc wordSet f + wordSet (Function.update g l' a) + {f l}
      = wordSet f + (wordSet (Function.update g l' a) + {f l}) := by abel
    _ = wordSet f + (wordSet g + {a}) := by rw [e₂]
    _ = (wordSet f + {a}) + wordSet g := by abel
    _ = (wordSet (Function.update f l a) + {f l}) + wordSet g := by rw [e₁]
    _ = _ := by abel
section Ring
variable {B τ : Type} [CommRing B] {k : ℕ} {x : (Fin k → τ) → B}
theorem mul_word_update
    (hrel : ∀ w₁ w₂ w₃ w₄ : Fin k → τ, wordSet w₁ + wordSet w₂ = wordSet w₃ + wordSet w₄ →
      x w₁ * x w₂ = x w₃ * x w₄)
    {i j : τ} {l₀ : Fin k} {r : B} (hu : IsUnit (x fun _ => i))
    (hr : r * x (fun _ => i) = x (Function.update (fun _ => i) l₀ j))
    (w : Fin k → τ) (l : Fin k) (hw : w l = i) : r * x w = x (Function.update w l j) := by
  refine hu.mul_right_cancel ?_
  have := hrel _ _ _ _ (wordSet_update_rel w (fun _ => i) l l₀ j hw)
  rw [← hr] at this
  rw [← this]
  ring
end Ring
section Root
variable {X : Scheme.{0}} {Q : LB X} {k : ℕ} (hk : 1 ≤ k) {τ : Type} (u : (Fin k → τ) → LB.Sec Q)
def oneLetter (i j : τ) : Fin k → τ := Function.update (fun _ => i) ⟨0, hk⟩ j
def VeroneseRel : Prop :=
  ∀ w₁ w₂ w₃ w₄ : Fin k → τ, wordSet w₁ + wordSet w₂ = wordSet w₃ + wordSet w₄ →
    ∀ c, (u w₁).f c * (u w₂).f c = (u w₃).f c * (u w₄).f c
def rootChart (i : τ) : X.Opens := nonzeroLocus (u fun _ => i)
def rootRatio (i j : τ) : Γ(X, rootChart u i) := secRatio (u fun _ => i) (u (oneLetter hk i j))
variable {u}
theorem VeroneseRel.resG (h : VeroneseRel u) {W : X.Opens} {c : Q.ι} (hc : W ≤ Q.U c)
    (w₁ w₂ w₃ w₄ : Fin k → τ) (hw : wordSet w₁ + wordSet w₂ = wordSet w₃ + wordSet w₄) :
    ReciprocityTheory.ChartRestriction.G.Geo.Tor.resG X hc ((u w₁).f c) * ReciprocityTheory.ChartRestriction.G.Geo.Tor.resG X hc ((u w₂).f c) =
      ReciprocityTheory.ChartRestriction.G.Geo.Tor.resG X hc ((u w₃).f c) * ReciprocityTheory.ChartRestriction.G.Geo.Tor.resG X hc ((u w₄).f c) := by
  rw [← map_mul, ← map_mul, h _ _ _ _ hw c]
variable (u)
theorem rootRatio_chart {W : X.Opens} {i : τ} (j : τ) {c : Q.ι} (hi : W ≤ rootChart u i) (hc : W ≤ Q.U c) :
    resG X hi (rootRatio hk u i j) * resG X hc ((u fun _ => i).f c) =
      resG X hc ((u (oneLetter hk i j)).f c) :=
  (secRatio_on _ _ c hi hc).symm
theorem rootRatio_self (i : τ) : rootRatio hk u i i = 1 := by
  have : oneLetter hk i i = fun _ => i := Function.update_eq_self (⟨0, hk⟩ : Fin k) (fun _ : Fin k => i)
  rw [rootRatio, this]
  exact secRatio_self _
variable {u}
theorem rootRatio_mul (h : VeroneseRel u) {W : X.Opens} {i j : τ} (l : τ) (hi : W ≤ rootChart u i)
    (hj : W ≤ rootChart u j) :
    resG X hi (rootRatio hk u i j) * resG X hj (rootRatio hk u j l) = resG X hi (rootRatio hk u i l) := by
  refine ext_charts (u fun _ => i) hi fun c => ?_
  have hc : W ⊓ Q.U c ≤ Q.U c := inf_le_right
  have hi' : W ⊓ Q.U c ≤ rootChart u i := inf_le_left.trans hi
  have hj' : W ⊓ Q.U c ≤ rootChart u j := inf_le_left.trans hj
  have ui : IsUnit (resG X hc ((u fun _ => i).f c)) := isUnit_resG_sec _ c hi' hc
  have uj : IsUnit (resG X hc ((u fun _ => j).f c)) := isUnit_resG_sec _ c hj' hc
  refine ui.mul_right_cancel ?_
  rw [map_mul, resG_resG, resG_resG, resG_resG]
  have e3 := mul_word_update (x := fun w => resG X hc ((u w).f c)) (h.resG hc) (i := j) (j := l)
    (l₀ := ⟨0, hk⟩) uj (rootRatio_chart hk u l hj' hc) (oneLetter hk i j) ⟨0, hk⟩
    (by simp [oneLetter])
  have e4 : Function.update (oneLetter hk i j) ⟨0, hk⟩ l = oneLetter hk i l :=
    Function.update_idem _ _ _
  rw [e4] at e3
  rw [rootRatio_chart hk u l hi' hc, mul_right_comm, rootRatio_chart hk u j hi' hc, mul_comm]
  exact e3
def rootG (h : VeroneseRel u) (i j : τ) : Γ(X, rootChart u i ⊓ rootChart u j)ˣ where
  val := resG X inf_le_left (rootRatio hk u i j)
  inv := resG X inf_le_right (rootRatio hk u j i)
  val_inv := by
    rw [rootRatio_mul hk h i inf_le_left inf_le_right, rootRatio_self, map_one]
  inv_val := by
    rw [rootRatio_mul hk h j inf_le_right inf_le_left, rootRatio_self, map_one]
def rootLB (h : VeroneseRel u) : LB X := ⟨τ, rootChart u, rootG hk h⟩
def rootIso (h : VeroneseRel u) : LB.Iso (pw (rootLB hk h) (k : ℤ)) Q where
  s p := (isUnit_resG_sec (u fun _ => (show τ from p.2)) p.1 inf_le_right inf_le_left).unit
section Pull
variable {Y : Scheme.{0}} (b : Y ⟶ X) {L : LB Y} {d D : ℤ} (hD : d * k = D)
  (a : τ → LB.Sec (pw L d)) (θ : LB.Iso (Q.pull b) (pw L D))
include hk in
theorem preimage_rootChart_le (hQ : Q.IsLB) (hL : L.IsLB)
    (hm : ∀ w, SecMaps θ (secPull (u w) b) (secMono hD a w)) (i : τ) :
    b ⁻¹ᵁ rootChart u i ≤ nonzeroLocus (a i) :=
  (nonzeroLocus_secPull _ _).ge.trans
    (((hm _).nonzeroLocus_eq (LB.isLB_pull hQ b) (isLB_pw hL D)).le.trans
      (nonzeroLocus_secMono_const hD a i hk).le)
def rootPullIso (h : VeroneseRel u) (hQ : Q.IsLB) (hL : L.IsLB)
    (hm : ∀ w, SecMaps θ (secPull (u w) b) (secMono hD a w)) :
    LB.Iso ((rootLB hk h).pull b) (pw L d) where
  s p := (isUnit_resG_sec (a (p.2 ⟨⟩)) p.1
    (inf_le_right.trans ((pull_U (rootLB hk h) b p.2).le.trans
      (preimage_rootChart_le hk b hD a θ hQ hL hm _))) inf_le_left).unit
end Pull
end Root
end GlobalTheory.CompanionTheory.FormalAlg


