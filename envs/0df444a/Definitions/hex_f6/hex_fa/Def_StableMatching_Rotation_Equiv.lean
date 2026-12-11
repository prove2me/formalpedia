-- Prove2me | Definitions.hex_f6.hex_fa.Def_StableMatching_Rotation_Equiv
-- name    : StableMatching_Rotation_Equiv
-- status  : Definition
-- author  : @Hikaru Wada
-- created : 2026-12-11T07:55:15.897594+00:00
-- url     : https://prove2.me/theorems/f6fa4573-483c-52ab-aa26-a5e1ab056d09
-- title:
--   Rotations as equivalence classes of cover edges
-- statement:
--   Defines edge equivalence by changed-pair data and the quotient Rotation. Provides the descended changed and new pairs, man containment, and equivSupIrred identifying the quotient with lattice join-irreducibles. The correspondence also yields finiteness.
-- source:
--   Original Lean module: https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Rotation/Equiv.lean
--   Lean source: https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Rotation/Equiv.lean#L8-L13, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Rotation/Equiv.lean#L15-L19, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Rotation/Equiv.lean#L21-L25, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Rotation/Equiv.lean#L27-L31
--   Lean code attribution: Hikaru Wada (software author), Apache-2.0.

import Mathlib
import Mathlib.Order.Irreducible
import Definitions.hex_78.hex_ce.Def_StableMatching_Algorithm_GaleShapley_Correctness
import Definitions.hex_a4.hex_df.Def_StableMatching_Algorithm_GaleShapley_Invariants
import Definitions.hex_34.hex_f4.Def_StableMatching_Algorithm_GaleShapley_Iteration
import Definitions.hex_89.hex_35.Def_StableMatching_Algorithm_GaleShapley_MatchingOutput
import Definitions.hex_6b.hex_3a.Def_StableMatching_Algorithm_GaleShapley_StableOutput
import Definitions.hex_a1.hex_98.Def_StableMatching_Algorithm_GaleShapley_State
import Definitions.hex_ad.hex_f3.Def_StableMatching_Algorithm_GaleShapley_Step
import Definitions.hex_9a.hex_54.Def_StableMatching_Algorithm_GaleShapley_Termination
import Definitions.hex_99.hex_aa.Def_StableMatching_Basic_Instance
import Definitions.hex_76.hex_d9.Def_StableMatching_Basic_Matching
import Definitions.hex_7c.hex_d2.Def_StableMatching_Basic_Preference
import Definitions.hex_89.hex_10.Def_StableMatching_Basic_Stability
import Definitions.hex_c5.hex_39.Def_StableMatching_Lattice_Distributive
import Definitions.hex_2c.hex_2e.Def_StableMatching_Lattice_Finite
import Definitions.hex_53.hex_e1.Def_StableMatching_Lattice_Lattice
import Definitions.hex_47.hex_a7.Def_StableMatching_Lattice_Operations
import Definitions.hex_17.hex_84.Def_StableMatching_Lattice_Order
import Definitions.hex_f4.hex_e6.Def_StableMatching_Lattice_PartnerThreshold
import Definitions.hex_80.hex_cd.Def_StableMatching_Rotation_Edge

variable {n : ℕ} {smp : StableMatching.SMP n}



namespace StableMatching

namespace SMP

namespace Rotation

def SMEdge.IsChangedPair
    (e : SMEdge smp)
    (m : smp.Man)
    (w : smp.Woman) : Prop :=
  e.source.matching.partnerOfMan m = w ∧
  e.target.matching.partnerOfMan m ≠ w

/-- ペア `(m, w)` が被覆辺の変更後ペアであること。 -/
def SMEdge.IsNewPair {smp : SMP n}
    (e : SMEdge smp) (m : smp.Man) (w : smp.Woman) : Prop :=
  e.target.matching.partnerOfMan m = w ∧
  e.source.matching.partnerOfMan m ≠ w

def SMEdge.Equivalent
    (e₁ e₂ : SMEdge smp) : Prop :=
  ∀ m w,
    e₁.IsChangedPair m w ↔
    e₂.IsChangedPair m w

theorem SMEdge.equivalent_refl
    (e : SMEdge smp) :
    e.Equivalent e := by
  intro m w₁
  rfl

theorem SMEdge.equivalent_symm
    {e₁ e₂ : SMEdge smp}
    (h : e₁.Equivalent e₂) :
    e₂.Equivalent e₁ := by
  intro m w₁
  exact Iff.symm (h m w₁)

theorem SMEdge.equivalent_trans
    {e₁ e₂ e₃ : SMEdge smp}
    (h₁₂ : e₁.Equivalent e₂)
    (h₂₃ : e₂.Equivalent e₃) :
    e₁.Equivalent e₃ := by
  intro m w₁
  exact Iff.trans (h₁₂ m w₁) (h₂₃ m w₁)

/-- 同じ変更前ペアを持つ被覆辺では、その男性の変更後の相手が一致する。 -/
theorem SMEdge.target_partnerOfMan_eq_of_isChangedPair {smp : SMP n}
    {e₁ e₂ : SMEdge smp} (m : smp.Man) (w : smp.Woman)
    (h₁ : e₁.IsChangedPair m w) (h₂ : e₂.IsChangedPair m w) :
    e₁.target.matching.partnerOfMan m = e₂.target.matching.partnerOfMan m := by
  have not_target_lt (a b : SMEdge smp) (ha : a.IsChangedPair m w)
      (hb : b.IsChangedPair m w) :
      ¬ (a.target.matching.partnerOfMan m ≺[m] b.target.matching.partnerOfMan m) := by
    intro hLt
    have hFromSource : b.source.matching.partnerOfMan m ≺[m] a.target.matching.partnerOfMan m := by
      have hLe := a.le m
      rw [ha.1] at hLe
      rw [hb.1]
      exact (m.prefers_iff_prefersOrEqual_and_ne _ _).mpr ⟨hLe, ha.2.symm⟩
    exact b.not_exists_intermediate_stable_partner m _ hFromSource hLt ⟨a.target, rfl⟩
  by_contra hNe
  rcases m.prefers_total hNe with hLt | hLt
  · exact not_target_lt e₁ e₂ h₁ h₂ hLt
  · exact not_target_lt e₂ e₁ h₂ h₁ hLt

/-- 同値な被覆辺は同じ変更後ペアを持つ。 -/
theorem SMEdge.isNewPair_iff_of_equivalent {smp : SMP n}
    {e₁ e₂ : SMEdge smp} (h : e₁.Equivalent e₂)
    (m : smp.Man) (w : smp.Woman) :
    e₁.IsNewPair m w ↔ e₂.IsNewPair m w := by
  have transfer {a b : SMEdge smp} (hab : a.Equivalent b) :
      a.IsNewPair m w → b.IsNewPair m w := by
    rintro ⟨hTarget, hSource⟩
    have hOld : a.IsChangedPair m (a.source.matching.partnerOfMan m) := by
      refine ⟨rfl, ?_⟩
      rw [hTarget]
      exact hSource.symm
    have hOld' := (hab m _).mp hOld
    have hTargets := SMEdge.target_partnerOfMan_eq_of_isChangedPair
      m (a.source.matching.partnerOfMan m) hOld hOld'
    refine ⟨hTargets.symm.trans hTarget, ?_⟩
    simpa only [hOld'.1] using hSource
  exact ⟨transfer h, transfer (SMEdge.equivalent_symm h)⟩

/-- 被覆辺に対応する元は、その変更前ペアの境界元に等しい。 -/
theorem SMEdge.supIrred_eq_partnerThreshold
    (e : SMEdge smp) {m : smp.Man} {w : smp.Woman}
    (h : e.IsChangedPair m w) :
    e.supIrred = Lattice.partnerThreshold m w := by
  obtain ⟨hSource, hTarget⟩ := h
  have hLe := e.le m
  rw [hSource] at hLe
  have hPref : w ≺[m] e.target.matching.partnerOfMan m :=
    (m.prefers_iff_prefersOrEqual_and_ne _ _).mpr ⟨hLe, hTarget.symm⟩
  have hWorse : ∃ P : StableMatching smp, w ≺[m] P.matching.partnerOfMan m := by
    exists e.target

  refine e.existsUnique_supIrred.unique e.supIrred_spec ⟨?_, ?_, ?_⟩
  · exact Lattice.supIrred_partnerThreshold m w ⟨e.source, hSource⟩ hWorse
  · exact (Lattice.partnerThreshold_le_iff m w hWorse e.target).mpr hPref
  · intro hLeSource
    have hPrefSource := (Lattice.partnerThreshold_le_iff m w hWorse e.source).mp hLeSource
    rw [hSource] at hPrefSource
    exact m.prefers_irrefl w hPrefSource

/-- 安定相手の境界元が被覆辺に対応する元と等しければ、そのペアは変更前ペアである。 -/
theorem SMEdge.isChangedPair_of_supIrred_eq_partnerThreshold
    (e : SMEdge smp) {m : smp.Man} {w : smp.Woman}
    (hStable : ∃ P : StableMatching smp, P.matching.partnerOfMan m = w)
    (hWorse : ∃ P : StableMatching smp, w ≺[m] P.matching.partnerOfMan m)
    (h : e.supIrred = Lattice.partnerThreshold m w) : e.IsChangedPair m w := by
  obtain ⟨hLeTarget, hNotLeSource⟩ := (e.supIrred_spec).2
  rw [h] at hLeTarget hNotLeSource
  have htarget := (Lattice.partnerThreshold_le_iff m w hWorse e.target).mp hLeTarget
  have hsource : e.source.matching.partnerOfMan m ≼[m] w := by
    apply (m.prefersOrEqual_iff_not_prefers _ _).mpr
    intro hlt
    exact hNotLeSource ((Lattice.partnerThreshold_le_iff m w hWorse e.source).mpr hlt)
  constructor
  · by_contra hne
    have hlt := (m.prefers_iff_prefersOrEqual_and_ne _ _).mpr ⟨hsource, hne⟩
    exact e.not_exists_intermediate_stable_partner m w hlt htarget hStable
  · intro heq
    rw [heq] at htarget
    exact m.prefers_irrefl w htarget

/-- 変更前ペアの集合が一致する被覆辺には、同じ `SupIrred` 元が対応する。 -/
theorem SMEdge.supIrred_eq_of_equivalent
    {e₁ e₂ : SMEdge smp} (h : e₁.Equivalent e₂) : e₁.supIrred = e₂.supIrred := by
  obtain ⟨m, hm⟩ := ((Lattice.lt_iff_le_and_not_eq_man e₁.source e₁.target).mp e₁.lt).2
  let w := e₁.source.matching.partnerOfMan m
  have hChanged : e₁.IsChangedPair m w :=
    ⟨rfl, ((m.prefers_iff_prefersOrEqual_and_ne _ _).mp hm).2.symm⟩
  have he1 := e₁.supIrred_eq_partnerThreshold hChanged
  have := (h m w).mp hChanged
  have he2 := e₂.supIrred_eq_partnerThreshold this
  rw [he1, he2]

def SMEdge.setoid (smp : SMP n) : Setoid (SMEdge smp) where
  r := SMEdge.Equivalent
  iseqv := {
    refl := equivalent_refl
    symm := equivalent_symm
    trans := equivalent_trans
  }

end Rotation

def Rotation (smp : SMP n) :=
  Quotient (Rotation.SMEdge.setoid smp)

namespace Rotation

def SMEdge.toRotation
    (e : SMEdge smp) :
    Rotation smp :=
  Quotient.mk (Rotation.SMEdge.setoid smp) e

theorem SMEdge.toRotation_eq_iff
    (e₁ e₂ : SMEdge smp) :
    e₁.toRotation = e₂.toRotation ↔ e₁.Equivalent e₂ := by
  apply Quotient.eq

/-- ペア `(m, w)` が回転の変更前ペアであること。 -/
def IsChangedPair {smp : SMP n}
    (ρ : Rotation smp) (m : smp.Man) (w : smp.Woman) : Prop :=
  Quotient.liftOn ρ
    (fun e : SMEdge smp => e.IsChangedPair m w)
    (fun _ _ h => propext (h m w))

/-- ペア `(m, w)` が回転の変更後ペアであること。 -/
def IsNewPair {smp : SMP n}
    (ρ : Rotation smp) (m : smp.Man) (w : smp.Woman) : Prop :=
  Quotient.liftOn ρ
    (fun e : SMEdge smp => e.IsNewPair m w)
    (fun _ _ h => propext (SMEdge.isNewPair_iff_of_equivalent h m w))

/-- 男性 `m` が回転 `ρ` に参加すること。 -/
def ContainsMan {smp : SMP n} (ρ : Rotation smp) (m : smp.Man) : Prop :=
  ∃ w : smp.Woman, ρ.IsChangedPair m w

/-- 代表辺とその回転は同じ変更前ペアを持つ。 -/
@[simp]
theorem SMEdge.toRotation_isChangedPair_iff {smp : SMP n}
    (e : SMEdge smp) (m : smp.Man) (w : smp.Woman) :
    e.toRotation.IsChangedPair m w ↔ e.IsChangedPair m w :=
  Iff.rfl

/-- 代表辺とその回転は同じ変更後ペアを持つ。 -/
@[simp]
theorem SMEdge.toRotation_isNewPair_iff {smp : SMP n}
    (e : SMEdge smp) (m : smp.Man) (w : smp.Woman) :
    e.toRotation.IsNewPair m w ↔ e.IsNewPair m w :=
  Iff.rfl

/-- 代表辺の両端で相手が変わる男性は、その回転に参加する。 -/
@[simp]
theorem SMEdge.toRotation_containsMan_iff {smp : SMP n}
    (e : SMEdge smp) (m : smp.Man) :
    e.toRotation.ContainsMan m ↔
      e.source.matching.partnerOfMan m ≠ e.target.matching.partnerOfMan m := by
  change (∃ w : smp.Woman, e.IsChangedPair m w) ↔ _
  constructor
  · rintro ⟨w, hSource, hTarget⟩
    rw [hSource]
    exact hTarget.symm
  · intro hChanged
    exact ⟨e.source.matching.partnerOfMan m, rfl, hChanged.symm⟩

/-- 回転を、代表する被覆辺に対応する `SupIrred` 元に写す。 -/
noncomputable def toSupIrred : Rotation smp → {j : StableMatching smp // SupIrred j} :=
  Quotient.lift
    (fun e : SMEdge smp => ⟨e.supIrred, e.supIrred_spec.1⟩)
    (fun _ _ h => Subtype.ext (SMEdge.supIrred_eq_of_equivalent h))

/-- 回転の変更前ペアの境界元は、その回転に対応する `SupIrred` 元である。 -/
theorem toSupIrred_val_eq_partnerThreshold {smp : SMP n}
    {ρ : Rotation smp} {m : smp.Man} {w : smp.Woman}
    (h : ρ.IsChangedPair m w) :
    (toSupIrred ρ).1 = Lattice.partnerThreshold m w := by
  revert h
  refine Quotient.inductionOn ρ ?_
  intro e hChanged
  change e.supIrred = Lattice.partnerThreshold m w
  exact e.supIrred_eq_partnerThreshold ((e.toRotation_isChangedPair_iff m w).mp hChanged)

/-- 回転から `SupIrred` 元への写像は単射である。 -/
theorem toSupIrred_injective {smp : SMP n} :
    Function.Injective (toSupIrred (smp := smp)) := by
  intro r₁ r₂
  refine Quotient.inductionOn₂ r₁ r₂ ?_
  intro e₁ e₂ h
  simp [toSupIrred] at h
  change e₁.toRotation = e₂.toRotation
  apply (SMEdge.toRotation_eq_iff e₁ e₂).mpr
  unfold SMEdge.Equivalent
  intro m w
  constructor
  . intro hchange
    have := SMEdge.supIrred_eq_partnerThreshold e₁ hchange
    rw [h] at this
    have hstable : ∃ P : StableMatching smp, P.matching.partnerOfMan m = w := by
      exists e₁.source
      exact hchange.1
    have hWorse : ∃ P : StableMatching smp, w ≺[m] P.matching.partnerOfMan m := by
      exists e₁.target
      have hstneq := hchange.2
      rw [← hchange.1] at *
      have hstle:= e₁.le m
      exact (m.prefers_iff_prefersOrEqual_and_ne _ _).mpr ⟨hstle, hstneq.symm⟩
    exact SMEdge.isChangedPair_of_supIrred_eq_partnerThreshold e₂ hstable hWorse this
  .
    intro hchange
    have := SMEdge.supIrred_eq_partnerThreshold e₂ hchange
    rw [← h] at this
    have hstable : ∃ P : StableMatching smp, P.matching.partnerOfMan m = w := by
      exists e₂.source
      exact hchange.1
    have hWorse : ∃ P : StableMatching smp, w ≺[m] P.matching.partnerOfMan m := by
      exists e₂.target
      have hstneq := hchange.2
      rw [← hchange.1] at *
      have hstle:= e₂.le m
      exact (m.prefers_iff_prefersOrEqual_and_ne _ _).mpr ⟨hstle, hstneq.symm⟩
    exact SMEdge.isChangedPair_of_supIrred_eq_partnerThreshold e₁ hstable hWorse this

/-- 回転から `SupIrred` 元への写像は全射である。 -/
theorem toSupIrred_surjective {smp : SMP n} :
    Function.Surjective (toSupIrred (smp := smp)) := by
  intro j'
  set j := j'.val
  have hSupIrred : SupIrred j := j'.property
  have h_not_bot := hSupIrred.1
  -- jより小さい要素を集めて、その中で極大元を取ると、jに対応する被覆辺が得られる。
  let S := {P : StableMatching smp | P < j}
  have hS_nonempty : S.Nonempty := by
    change ∃ P : StableMatching smp, P < j
    exact not_isMin_iff.mp h_not_bot
  -- 非空であり、有限集合であるため、極大元が存在する。
  have hS_finite : S.Finite := S.toFinite
  obtain ⟨M, hM_in_S, hM_max⟩ := hS_finite.exists_maximal hS_nonempty
  simp at hM_max
  -- Mとjが被覆関係にあることを示す。
  have hM_lt_j : M ⋖ j := by
    refine ⟨ hM_in_S, ?_ ⟩
    intro c hMc hcj
    have hc_in_S : c ∈ S := hcj
    have := hM_max hc_in_S hMc.le
    -- M < c と C ≤ M から矛盾が生じる。
    exact not_le_of_gt hMc this
  let e := SMEdge.mk M j hM_lt_j
  exists e.toRotation
  apply Subtype.ext
  change e.supIrred = j
  have he_uniq := e.existsUnique_supIrred
  have he_sqec := e.supIrred_spec
  -- SupIrred jはすでに証明されているので、残りの2つの条件を示す
  have : SupIrred j ∧ j ≤ e.target ∧ ¬(j ≤ e.source) := by
    refine ⟨hSupIrred, ?_, ?_⟩
    . rfl
    .
      simp [e]
      exact not_le_of_gt hM_lt_j.lt
  exact he_uniq.unique he_sqec this

/-- 回転と安定マッチングの `SupIrred` 元の間の全単射。 -/
noncomputable def equivSupIrred {smp : SMP n} :
    Rotation smp ≃ {j : StableMatching smp // SupIrred j} :=
  Equiv.ofBijective (toSupIrred (smp := smp))
    ⟨toSupIrred_injective, toSupIrred_surjective⟩

/-- 安定結婚問題の回転の集合は有限である。 -/
instance rotationFinite {smp : SMP n} : Finite (Rotation smp) :=
  Finite.of_injective (equivSupIrred (smp := smp))
    (equivSupIrred (smp := smp)).injective

end Rotation

end SMP

end StableMatching


