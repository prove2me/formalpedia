-- Prove2me | solution 1 for SPGT.S58.crst_5_8_claim1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:10:45.860143+00:00
-- url     : https://prove2.me/submissions/1da4dedc-0769-4564-8098-1fa30b84ef3c

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_83.hex_74.Def_SPGT_S58d
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem
open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT
namespace S58dC1
theorem nodup_len1 {V : Type*} (l : List V) (hl : l.Nodup) (x : V) (h1 : l.head? = some x)
    (h2 : l.getLast? = some x) : l.length = 1 := by
  rcases l with _ | ⟨a, t⟩
  · simp at h1
  · simp at h1; subst h1
    rcases t with _ | ⟨b, t⟩
    · rfl
    · exfalso
      have hm : (b :: t).getLast (by simp) ∈ b :: t := List.getLast_mem _
      rw [List.getLast?_cons_cons] at h2
      rw [List.getLast?_eq_some_getLast (by simp)] at h2
      simp only [Option.some.injEq] at h2
      rw [h2] at hm
      exact (List.nodup_cons.mp hl).1 hm
end S58dC1
open S58dC1
theorem solution {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (R : W → W → List V) (hR : IsAppearance J G R) (X : Set V)
    (hX : X ⊆ appVerts J R) (hnl : ¬ IsLocal J (appS R) (appN J R) X) :
    ∃ x₁ ∈ X, ∃ x₂ ∈ X, ¬ IsLocal J (appS R) (appN J R) {x₁, x₂} := by
  classical
  obtain ⟨hpath, hdisj, -, -, ⟨col, hcol⟩⟩ := hR
  have hS : ∀ u v a b, J.Adj u v → J.Adj a b → ∀ x, x ∈ R u v → x ∈ R a b → s(u, v) = s(a, b) := by
    intro u v a b huv hab x hx1 hx2
    by_contra hne
    exact hdisj u v a b huv hab hne x hx1 hx2
  have hrev : ∀ u v, J.Adj u v → ∀ x, x ∈ R v u ↔ x ∈ R u v := by
    intro u v huv x; rw [(hpath u v huv).2]; simp
  have hNmem : ∀ a x, x ∈ appN J R a → ∃ t, J.Adj a t ∧ x ∈ R a t ∧ (R a t).head? = some x := by
    rintro a x ⟨t, hat, ht⟩
    exact ⟨t, hat, List.mem_of_head? ht, ht⟩
  have hNR : ∀ a u v x, J.Adj u v → x ∈ R u v → x ∈ appN J R a → a = u ∨ a = v := by
    intro a u v x huv hx hxa
    obtain ⟨t, hat, hxt, -⟩ := hNmem a x hxa
    have := hS a t u v hat huv x hxt hx
    rcases Sym2.eq_iff.mp this with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  have hhead : ∀ u v x, J.Adj u v → x ∈ R u v → x ∈ appN J R u → (R u v).head? = some x := by
    intro u v x huv hx hxu
    obtain ⟨t, hut, hxt, hh⟩ := hNmem u x hxu
    have := hS u t u v hut huv x hxt hx
    rcases Sym2.eq_iff.mp this with ⟨-, h⟩ | ⟨h1, h2⟩
    · rw [← h]; exact hh
    · exact absurd h1 (huv.ne)
  have hlen1 : ∀ u v x, J.Adj u v → x ∈ R u v → x ∈ appN J R u → x ∈ appN J R v →
      (R u v).length = 1 := by
    intro u v x huv hx hxu hxv
    have h1 := hhead u v x huv hx hxu
    have h2 := hhead v u x huv.symm ((hrev u v huv x).mpr hx) hxv
    rw [(hpath u v huv).2, List.head?_reverse] at h2
    exact nodup_len1 _ (hpath u v huv).1.2.1 x h1 h2
  have hloc2 : ∀ x y, IsLocal J (appS R) (appN J R) {x, y} →
      (∃ a, x ∈ appN J R a ∧ y ∈ appN J R a) ∨
      (∃ a b, J.Adj a b ∧ x ∈ R a b ∧ y ∈ R a b) := by
    rintro x y (⟨a, ha⟩ | ⟨a, b, hab, h⟩)
    · exact Or.inl ⟨a, ha (by simp), ha (by simp)⟩
    · exact Or.inr ⟨a, b, hab, h (by simp), h (by simp)⟩
  by_contra hall
  push Not at hall
  have hpair : ∀ x ∈ X, ∀ y ∈ X, (∃ a, x ∈ appN J R a ∧ y ∈ appN J R a) ∨
      (∃ a b, J.Adj a b ∧ x ∈ R a b ∧ y ∈ R a b) :=
    fun x hx y hy => hloc2 x y (hall x hx y hy)
  obtain ⟨x₁, hx₁⟩ : X.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have : 0 < Fintype.card W := by have := hJ.1; omega
    obtain ⟨w⟩ := Fintype.card_pos_iff.mp this
    exact hnl (Or.inl ⟨w, by rw [h]; exact Set.empty_subset _⟩)
  have hE : ∀ x ∈ X, ∃ a, x ∈ appN J R a := by
    intro x hx
    by_contra hno
    push Not at hno
    obtain ⟨u, v, huv, hxuv⟩ := hX hx
    apply hnl
    refine Or.inr ⟨u, v, huv, fun y hy => ?_⟩
    rcases hpair x hx y hy with ⟨a, ha, -⟩ | ⟨a, b, hab, hxa, hya⟩
    · exact absurd ha (hno a)
    · have := hS a b u v hab huv x hxa hxuv
      show y ∈ R u v
      rcases Sym2.eq_iff.mp this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hya
      · exact (hrev _ _ hab.symm y).mp hya
  obtain ⟨w, hx₁w⟩ := hE x₁ hx₁
  obtain ⟨w', hww', hx₁R, -⟩ := hNmem w x₁ hx₁w
  obtain ⟨x₂, hx₂, hx₂w⟩ : ∃ x₂ ∈ X, x₂ ∉ appN J R w := by
    by_contra h; push Not at h; exact hnl (Or.inl ⟨w, h⟩)
  obtain ⟨x₃, hx₃, hx₃R⟩ : ∃ x₃ ∈ X, x₃ ∉ R w w' := by
    by_contra h; push Not at h; exact hnl (Or.inr ⟨w, w', hww', h⟩)
  have hsameB : ∀ y a b, J.Adj a b → x₁ ∈ R a b → y ∈ R a b → y ∈ R w w' := by
    intro y a b hab hxa hya
    have := hS a b w w' hab hww' x₁ hxa hx₁R
    rcases Sym2.eq_iff.mp this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hya
    · exact (hrev _ _ hab.symm y).mp hya
  have hne : w ≠ w' := hww'.ne
  rcases hpair x₁ hx₁ x₂ hx₂ with ⟨a, hx₁a, hx₂a⟩ | ⟨a, b, hab, hxa, hya⟩
  · 
    have ha : a = w' := by
      rcases hNR a w w' x₁ hww' hx₁R hx₁a with rfl | rfl
      · exact absurd hx₂a hx₂w
      · rfl
    subst ha
    have hl1 := hlen1 w a x₁ hww' hx₁R hx₁w hx₁a
    have hRww : ∀ y, y ∈ R w a → y = x₁ := by
      intro y hy
      have h1 := hhead w a x₁ hww' hx₁R hx₁w
      rcases hR' : R w a with _ | ⟨z, t⟩
      · rw [hR'] at hl1; simp at hl1
      · rw [hR'] at hl1 h1 hy
        simp at hl1 h1; subst hl1; simp at hy; rw [hy, h1]
    obtain ⟨x₄, hx₄, hx₄a⟩ : ∃ x₄ ∈ X, x₄ ∉ appN J R a := by
      by_contra h; push Not at h; exact hnl (Or.inl ⟨a, h⟩)
    have hx₄w : x₄ ∈ appN J R w := by
      rcases hpair x₁ hx₁ x₄ hx₄ with ⟨e, hx₁e, hx₄e⟩ | ⟨e, f, hef, hxe, hye⟩
      · rcases hNR e w a x₁ hww' hx₁R hx₁e with rfl | rfl
        · exact hx₄e
        · exact absurd hx₄e hx₄a
      · have := hRww x₄ (hsameB x₄ e f hef hxe hye)
        subst this; exact absurd hx₁a hx₄a
    obtain ⟨c, hac, hx₂c, hx₂h⟩ := hNmem a x₂ hx₂a
    obtain ⟨d, hwd, hx₄d, hx₄h⟩ := hNmem w x₄ hx₄w
    have hcw : c ≠ w := by
      rintro rfl
      have := hRww x₂ ((hrev _ _ hww' x₂).mp hx₂c)
      subst this; exact hx₂w hx₁w
    have hda : d ≠ a := by
      rintro rfl
      have := hRww x₄ hx₄d
      subst this; exact hx₄a hx₁a
    rcases hpair x₂ hx₂ x₄ hx₄ with ⟨e, hx₂e, hx₄e⟩ | ⟨e, f, hef, hxe, hye⟩
    · rcases hNR e a c x₂ hac hx₂c hx₂e with rfl | rfl
      · exact hx₄a hx₄e
      · rcases hNR e w d x₄ hwd hx₄d hx₄e with rfl | rfl
        · exact hcw rfl
        · 
          have l2 := hlen1 a e x₂ hac hx₂c hx₂a hx₂e
          have l3 := hlen1 w e x₄ hwd hx₄d hx₄w hx₄e
          have c1 := hcol w a hww'
          have c2 := hcol a e hac
          have c3 := hcol w e hwd
          rw [hl1] at c1; rw [l2] at c2; rw [l3] at c3
          revert c1 c2 c3
          generalize col w = p; generalize col a = q; generalize col e = r
          revert p q r; decide
    · have h1 := hS e f a c hef hac x₂ hxe hx₂c
      have h2 := hS e f w d hef hwd x₄ hye hx₄d
      rw [h1] at h2
      rcases Sym2.eq_iff.mp h2 with ⟨h, -⟩ | ⟨h, -⟩
      · exact hne h.symm
      · exact hda h.symm
  · 
    have hx₂R := hsameB x₂ a b hab hxa hya
    obtain ⟨b₂, hx₂b⟩ := hE x₂ hx₂
    have hx₂w' : x₂ ∈ appN J R w' := by
      rcases hNR b₂ w w' x₂ hww' hx₂R hx₂b with rfl | rfl
      · exact absurd hx₂b hx₂w
      · exact hx₂b
    have hx₃w' : x₃ ∈ appN J R w' := by
      rcases hpair x₂ hx₂ x₃ hx₃ with ⟨e, hx₂e, hx₃e⟩ | ⟨e, f, hef, hxe, hye⟩
      · rcases hNR e w w' x₂ hww' hx₂R hx₂e with rfl | rfl
        · exact absurd hx₂e hx₂w
        · exact hx₃e
      · have := hS e f w w' hef hww' x₂ hxe hx₂R
        rcases Sym2.eq_iff.mp this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd hye hx₃R
        · exact absurd ((hrev _ _ hef.symm x₃).mp hye) hx₃R
    obtain ⟨t, hw't, hx₃t, -⟩ := hNmem w' x₃ hx₃w'
    have hx₃w : x₃ ∉ appN J R w := by
      intro h
      rcases hNR w w' t x₃ hw't hx₃t h with h1 | h1
      · exact hne h1
      · subst h1; exact hx₃R ((hrev _ _ hww' x₃).mp hx₃t)
    have hx₁w' : x₁ ∈ appN J R w' := by
      rcases hpair x₁ hx₁ x₃ hx₃ with ⟨e, hx₁e, hx₃e⟩ | ⟨e, f, hef, hxe, hye⟩
      · rcases hNR e w w' x₁ hww' hx₁R hx₁e with rfl | rfl
        · exact absurd hx₃e hx₃w
        · exact hx₁e
      · exact absurd (hsameB x₃ e f hef hxe hye) hx₃R
    have hl1 := hlen1 w w' x₁ hww' hx₁R hx₁w hx₁w'
    have h1 := hhead w w' x₁ hww' hx₁R hx₁w
    have : x₂ = x₁ := by
      rcases hR' : R w w' with _ | ⟨z, tl⟩
      · rw [hR'] at hl1; simp at hl1
      · rw [hR'] at hl1 h1 hx₂R
        simp at hl1 h1; subst hl1; simp at hx₂R; rw [hx₂R, h1]
    subst this
    exact hx₂w hx₁w
