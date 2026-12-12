-- Prove2me | Definitions.hex_0c.hex_81.Def_HeilGiraudinCompositeOrbit
-- name    : HeilGiraudinCompositeOrbit
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T15:05:44.153816+00:00
-- url     : https://prove2.me/theorems/0c8165ce-9489-5fe2-a269-c19b034f3e79
-- title:
--   Heilbronn Giraudin module GiraudinCompositeOrbit
-- statement:
--   Module `GiraudinCompositeOrbit` of the Giraudin Heilbronn family construction (six-level digit design, lift box division by $r^3$), as part of the Heilbronn family theorem upload. Definitions and proved lemmas from mvp593/math heilbronn-triangle, retargeted to Lean v4.33.1 with minimal drift fixes documented in the branch.
-- source:
--   mvp593/math heilbronn-triangle/Submission/GiraudinCompositeOrbit.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1 (ite/dite renames, prod_le_prod, isClosed_of_discrete, convert fixes).

import Definitions.hex_da.hex_68.Def_HeilGiraudinOrbitSampling

/-! Chinese-remainder decomposition of the special linear orbit (§3.3). -/
namespace Heilbronn.Giraudin.OrbitSampling

noncomputable section

variable {m n : ℕ} (hc : m.Coprime n)

def crtLeft : ZMod (m * n) →+* ZMod m :=
  (RingHom.fst (ZMod m) (ZMod n)).comp (ZMod.chineseRemainder hc).toRingHom

def crtRight : ZMod (m * n) →+* ZMod n :=
  (RingHom.snd (ZMod m) (ZMod n)).comp (ZMod.chineseRemainder hc).toRingHom

lemma crt_joint_injective {a b : ZMod (m * n)}
    (h₁ : crtLeft hc a = crtLeft hc b) (h₂ : crtRight hc a = crtRight hc b) : a = b :=
  (ZMod.chineseRemainder hc).injective (Prod.ext h₁ h₂)

abbrev projectSL {a b : ℕ} (f : ZMod a →+* ZMod b) : MainGroup a →* MainGroup b :=
  Matrix.SpecialLinearGroup.map f

/-- A pair of special linear matrices lifts without any unit-entry assumption. -/
theorem exists_crt_sl (G₁ : MainGroup m) (G₂ : MainGroup n) :
    ∃ G : MainGroup (m * n), projectSL (crtLeft hc) G = G₁ ∧
      projectSL (crtRight hc) G = G₂ := by
  let A : Matrix (Fin 3) (Fin 3) (ZMod (m * n)) :=
    Matrix.of fun i j => (ZMod.chineseRemainder hc).symm (G₁.val i j, G₂.val i j)
  have h₁ : A.map (crtLeft hc) = G₁.val := by
    ext i j
    exact congrArg Prod.fst ((ZMod.chineseRemainder hc).apply_symm_apply (G₁.val i j, G₂.val i j))
  have h₂ : A.map (crtRight hc) = G₂.val := by
    ext i j
    exact congrArg Prod.snd ((ZMod.chineseRemainder hc).apply_symm_apply (G₁.val i j, G₂.val i j))
  have hA : A.det = 1 := by
    apply crt_joint_injective hc
    · rw [(crtLeft hc).map_det]
      change (A.map (crtLeft hc)).det = crtLeft hc 1
      rw [h₁, G₁.prop, map_one]
    · rw [(crtRight hc).map_det]
      change (A.map (crtRight hc)).det = crtRight hc 1
      rw [h₂, G₂.prop, map_one]
  exact ⟨⟨A, hA⟩, Subtype.ext h₁, Subtype.ext h₂⟩

abbrev Cols (d : ℕ) := Fin 3 → Fin 3 → ZMod d

def projectCols {a b : ℕ} (f : ZMod a →+* ZMod b) (C : Cols a) : Cols b :=
  fun j i => f (C j i)

lemma projectCols_smul {a b : ℕ} (f : ZMod a →+* ZMod b) (G : MainGroup a) (C : Cols a) :
    projectCols f (G • C) = projectSL f G • projectCols f C := by
  funext j i
  change f (∑ t, G.val i t * C j t) = ∑ t, f (G.val i t) * f (C j t)
  simp only [map_sum, map_mul]

/-- The orbit over a composite modulus is the product of the two projected orbits. -/
def crtOrbitEquiv (C : Cols (m * n)) :
    MulAction.orbit (MainGroup (m * n)) C ≃
    MulAction.orbit (MainGroup m) (projectCols (crtLeft hc) C) ×
      MulAction.orbit (MainGroup n) (projectCols (crtRight hc) C) := by
  let F : MulAction.orbit (MainGroup (m * n)) C →
      MulAction.orbit (MainGroup m) (projectCols (crtLeft hc) C) ×
        MulAction.orbit (MainGroup n) (projectCols (crtRight hc) C) := fun A =>
    (⟨projectCols (crtLeft hc) A.val, by
      obtain ⟨G, hG⟩ := A.prop
      exact ⟨projectSL (crtLeft hc) G, (projectCols_smul _ G C).symm.trans
        (congrArg (projectCols (crtLeft hc)) hG)⟩⟩,
     ⟨projectCols (crtRight hc) A.val, by
      obtain ⟨G, hG⟩ := A.prop
      exact ⟨projectSL (crtRight hc) G, (projectCols_smul _ G C).symm.trans
        (congrArg (projectCols (crtRight hc)) hG)⟩⟩)
  refine Equiv.ofBijective F ⟨?_, ?_⟩
  · intro A B h
    apply Subtype.ext
    funext j i
    apply crt_joint_injective hc
    · exact congrFun (congrFun (congrArg (fun z => z.1.val) h) j) i
    · exact congrFun (congrFun (congrArg (fun z => z.2.val) h) j) i
  · rintro ⟨A, B⟩
    obtain ⟨G₁, h₁⟩ := A.prop
    obtain ⟨G₂, h₂⟩ := B.prop
    obtain ⟨G, hG₁, hG₂⟩ := exists_crt_sl hc G₁ G₂
    refine ⟨⟨G • C, ⟨G, rfl⟩⟩, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
    · change projectCols (crtLeft hc) (G • C) = A.val
      rw [projectCols_smul, hG₁]
      exact h₁
    · change projectCols (crtRight hc) (G • C) = B.val
      rw [projectCols_smul, hG₂]
      exact h₂

theorem card_crt_orbit [NeZero m] [NeZero n] [NeZero (m * n)] (C : Cols (m * n)) :
    (orbitFinset (MainGroup (m * n)) C).card =
      (orbitFinset (MainGroup m) (projectCols (crtLeft hc) C)).card *
      (orbitFinset (MainGroup n) (projectCols (crtRight hc) C)).card := by
  simp only [card_orbitFinset, ← Nat.card_prod]
  exact Nat.card_congr (crtOrbitEquiv hc C)

end
end Heilbronn.Giraudin.OrbitSampling

#print axioms Heilbronn.Giraudin.OrbitSampling.card_crt_orbit


