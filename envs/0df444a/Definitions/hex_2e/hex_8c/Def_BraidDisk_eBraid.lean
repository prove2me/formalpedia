-- Prove2me | Definitions.hex_2e.hex_8c.Def_BraidDisk_eBraid
-- name    : BraidDisk_eBraid
-- status  : Definition
-- author  : @LG
-- created : 2026-11-28T02:01:25.906649+00:00
-- url     : https://prove2.me/theorems/2e8c3ef0-db58-4fb4-83af-9d9a2c1b1db6
-- title:
--   The elementary braids $\sigma_i$ and the map from the free group
-- statement:
--   For each $i \in \mathrm{Fin}(n-1)$ the **elementary braid** $\sigma_i$ (the source's section 2.3, Figuras 2.20–2.21) is the geometric braid in which strand $i$ crosses in front of strand $i+1$ — with strand $i$ staying at the larger depth coordinate along the crossing — while every other strand runs vertically; $\sigma_i^{-1}$ has strand $i+1$ in front. Formally the crossing separates the two moving strands in depth by $\pm\tfrac14$ times the tent map $z \mapsto 2\min(z,1-z)$, which vanishes at both faces, so that at the top face every strand sits at its own anchor and at the bottom face the strands sit at the anchors of $\pi_i(j)$, where $\pi_i$ transposes $i$ and $i+1$ (`Equiv.swap`).
--
--   Finally, `wordBraid n : FreeGroup (Fin (n-1)) →* BraidGroup n` is the homomorphism sending the $i$-th free generator to the class of $\sigma_i$: the map whose surjectivity is the source's Proposição 2.3.9 (every braid is a word in the $\sigma_i^{\pm 1}$) and which descends to the isomorphism of Teorema 2.3.11 (Artin's presentation).
-- source:
--   Gisele Lima de Amorim, O Grupo das Tranças no Disco Unitário como Aplicação de Grupos Quocientes, TCC (Bacharelado em Matemática), Universidade Federal de Alagoas, 2023, https://perma.cc/GLU4-9VF2, section 2.3, Proposição 2.3.9, Teorema 2.3.11, pp. 50, 52

import Mathlib
import Definitions.hex_57.hex_99.Def_BraidDisk_BraidOps

/-!
# The elementary braids and the map from the free group

This file formalizes the elementary geometric braids of the source
(Amorim, *O Grupo das Tranças no Disco Unitário como Aplicação de Grupos Quocientes*,
UFAL 2023, section 2.3): the braid $\sigma_i$ in which strand $i$ crosses in front of
strand $i+1$ while every other strand runs vertically, its inverse, and the
homomorphism from the free group on $n-1$ generators to $B_n$ sending the $i$-th
generator to the class of $\sigma_i$ (the map whose surjectivity is
Proposição 2.3.9 and which descends to the isomorphism of Teorema 2.3.11).

The crossing is realized inside the faithful projection by letting the two moving
strands separate in the depth coordinate $x$ by $\pm\frac14$ times the tent map
$z \mapsto 2\min(z, 1-z)$, which vanishes at both faces of the cube, while their
projection coordinates interpolate linearly between the anchors.
-/

namespace BraidDisk

open scoped unitInterval
open Set

/-- The inclusion of the first $n-1$ strand indices into `Fin n`. -/
def embed (n : ℕ) (i : Fin (n - 1)) : Fin n := ⟨(i : ℕ), by have := i.2; omega⟩

/-- The index $i + 1$ viewed in `Fin n`. -/
def iSucc (n : ℕ) (i : Fin (n - 1)) : Fin n := ⟨(i : ℕ) + 1, by have := i.2; omega⟩

theorem embed_ne_iSucc (n : ℕ) (i : Fin (n - 1)) : embed n i ≠ iSucc n i := by
  intro h
  have hval : (i : ℕ) = (i : ℕ) + 1 := congrArg Fin.val h
  omega

theorem embed_lt_iSucc (n : ℕ) (i : Fin (n - 1)) : (embed n i : ℕ) < iSucc n i := by
  show (i : ℕ) < (i : ℕ) + 1
  omega

theorem iSucc_ne_embed (n : ℕ) (i : Fin (n - 1)) : iSucc n i ≠ embed n i :=
  fun hc => embed_ne_iSucc n i hc.symm

/-- The strand map of the elementary braid $\sigma_i$: strand `embed n i` moves from
$A_i$ to $A_{i+1}$ passing in front (larger depth coordinate), strand `iSucc n i`
moves back passing behind, and every other strand is vertical. -/
noncomputable def eStrand (n : ℕ) (i : Fin (n - 1)) (j : Fin n) (z : I) : ℝ × ℝ :=
  if j = embed n i then
    (1 / 2 + (1 / 4) * ((tent z : I) : ℝ),
      (1 - ((z : I) : ℝ)) * (anchor n (embed n i)).2
        + ((z : I) : ℝ) * (anchor n (iSucc n i)).2)
  else if j = iSucc n i then
    (1 / 2 - (1 / 4) * ((tent z : I) : ℝ),
      (1 - ((z : I) : ℝ)) * (anchor n (iSucc n i)).2
        + ((z : I) : ℝ) * (anchor n (embed n i)).2)
  else anchor n j

theorem eStrand_embed (n : ℕ) (i : Fin (n - 1)) (z : I) :
    eStrand n i (embed n i) z
      = (1 / 2 + (1 / 4) * ((tent z : I) : ℝ),
          (1 - ((z : I) : ℝ)) * (anchor n (embed n i)).2
            + ((z : I) : ℝ) * (anchor n (iSucc n i)).2) := by
  unfold eStrand
  rw [if_pos (rfl : embed n i = embed n i)]

theorem eStrand_iSucc (n : ℕ) (i : Fin (n - 1)) (z : I) :
    eStrand n i (iSucc n i) z
      = (1 / 2 - (1 / 4) * ((tent z : I) : ℝ),
          (1 - ((z : I) : ℝ)) * (anchor n (iSucc n i)).2
            + ((z : I) : ℝ) * (anchor n (embed n i)).2) := by
  unfold eStrand
  rw [if_neg (iSucc_ne_embed n i), if_pos (rfl : iSucc n i = iSucc n i)]

theorem eStrand_other (n : ℕ) (i : Fin (n - 1)) {j : Fin n} (hj₁ : j ≠ embed n i)
    (hj₂ : j ≠ iSucc n i) (z : I) : eStrand n i j z = anchor n j := by
  simp only [eStrand, if_neg hj₁, if_neg hj₂]

theorem eStrand_embed_fst (n : ℕ) (i : Fin (n - 1)) (t : I) :
    (eStrand n i (embed n i) t).1 = (1 : ℝ) / 2 + (1 : ℝ) / 4 * ((tent t : I) : ℝ) := by
  rw [eStrand_embed]

theorem eStrand_embed_snd (n : ℕ) (i : Fin (n - 1)) (t : I) :
    (eStrand n i (embed n i) t).2
      = (1 - ((t : I) : ℝ)) * (anchor n (embed n i)).2
        + ((t : I) : ℝ) * (anchor n (iSucc n i)).2 := by
  rw [eStrand_embed]

theorem eStrand_iSucc_fst (n : ℕ) (i : Fin (n - 1)) (t : I) :
    (eStrand n i (iSucc n i) t).1 = (1 : ℝ) / 2 - (1 : ℝ) / 4 * ((tent t : I) : ℝ) := by
  rw [eStrand_iSucc]

theorem eStrand_iSucc_snd (n : ℕ) (i : Fin (n - 1)) (t : I) :
    (eStrand n i (iSucc n i) t).2
      = (1 - ((t : I) : ℝ)) * (anchor n (iSucc n i)).2
        + ((t : I) : ℝ) * (anchor n (embed n i)).2 := by
  rw [eStrand_iSucc]

/-- At the top face every strand of $\sigma_i$ sits at its anchor. -/
theorem eStrand_at_zero (n : ℕ) (i : Fin (n - 1)) (j : Fin n) :
    eStrand n i j 0 = anchor n j := by
  by_cases hj : j = embed n i
  · subst hj
    rw [eStrand_embed]
    have ht : ((tent (0 : I) : I) : ℝ) = 0 := by
      show (2 : ℝ) * min (((0 : I) : I) : ℝ) (1 - (((0 : I) : I) : ℝ)) = 0
      norm_num
    have hz : ((0 : I) : ℝ) = 0 := rfl
    rw [ht, hz]
    exact Prod.ext (by norm_num [anchor]) (by ring)
  · by_cases hj' : j = iSucc n i
    · subst hj'
      rw [eStrand_iSucc]
      have ht : ((tent (0 : I) : I) : ℝ) = 0 := by
        show (2 : ℝ) * min (((0 : I) : I) : ℝ) (1 - (((0 : I) : I) : ℝ)) = 0
        norm_num
      have hz : ((0 : I) : ℝ) = 0 := rfl
      rw [ht, hz]
      exact Prod.ext (by norm_num [anchor]) (by ring)
    · exact eStrand_other n i hj hj' 0

/-- At the bottom face strand $j$ of $\sigma_i$ sits at the anchor of
$\pi_i(j)$, where $\pi_i$ swaps $i$ and $i+1$. -/
theorem eStrand_at_one (n : ℕ) (i : Fin (n - 1)) (j : Fin n) :
    eStrand n i j 1 = anchor n (Equiv.swap (embed n i) (iSucc n i) j) := by
  by_cases hj : j = embed n i
  · subst hj
    rw [eStrand_embed, Equiv.swap_apply_left]
    have ht : ((tent (1 : I) : I) : ℝ) = 0 := by
      show (2 : ℝ) * min (((1 : I) : I) : ℝ) (1 - (((1 : I) : I) : ℝ)) = 0
      norm_num
    have hz : ((1 : I) : ℝ) = 1 := rfl
    rw [ht, hz]
    exact Prod.ext (by norm_num [anchor]) (by ring)
  · by_cases hj' : j = iSucc n i
    · subst hj'
      rw [eStrand_iSucc, Equiv.swap_apply_right]
      have ht : ((tent (1 : I) : I) : ℝ) = 0 := by
        show (2 : ℝ) * min (((1 : I) : I) : ℝ) (1 - (((1 : I) : I) : ℝ)) = 0
        norm_num
      have hz : ((1 : I) : ℝ) = 1 := rfl
      rw [ht, hz]
      exact Prod.ext (by norm_num [anchor]) (by ring)
    · rw [eStrand_other n i hj hj', Equiv.swap_apply_of_ne_of_ne hj hj']

theorem eStrand_continuous (n : ℕ) (i : Fin (n - 1)) (j : Fin n) :
    Continuous (eStrand n i j) := by
  by_cases hj : j = embed n i
  · subst hj
    have hval : Continuous fun z : I => ((z : I) : ℝ) := continuous_subtype_val
    have hty : Continuous fun z : I => ((tent z : I) : ℝ) :=
      continuous_subtype_val.comp tent_continuous
    have hA : Continuous fun z : I => (anchor n (embed n i)).2 := continuous_const
    have hB : Continuous fun z : I => (anchor n (iSucc n i)).2 := continuous_const
    have h1 : Continuous fun z : I =>
        ((1 : ℝ) / 2 + (1 : ℝ) / 4 * ((tent z : I) : ℝ),
          (1 - ((z : I) : ℝ)) * (anchor n (embed n i)).2
            + ((z : I) : ℝ) * (anchor n (iSucc n i)).2) :=
      (continuous_const.add (continuous_const.mul hty)).prodMk
        (((continuous_const.sub hval).mul hA).add (hval.mul hB))
    exact h1.congr fun z => (eStrand_embed n i z).symm
  · by_cases hj' : j = iSucc n i
    · subst hj'
      have hval : Continuous fun z : I => ((z : I) : ℝ) := continuous_subtype_val
      have hty : Continuous fun z : I => ((tent z : I) : ℝ) :=
        continuous_subtype_val.comp tent_continuous
      have hA : Continuous fun z : I => (anchor n (iSucc n i)).2 := continuous_const
      have hB : Continuous fun z : I => (anchor n (embed n i)).2 := continuous_const
      have h1 : Continuous fun z : I =>
          ((1 : ℝ) / 2 - (1 : ℝ) / 4 * ((tent z : I) : ℝ),
            (1 - ((z : I) : ℝ)) * (anchor n (iSucc n i)).2
              + ((z : I) : ℝ) * (anchor n (embed n i)).2) :=
        (continuous_const.sub (continuous_const.mul hty)).prodMk
          (((continuous_const.sub hval).mul hA).add (hval.mul hB))
      exact h1.congr fun z => (eStrand_iSucc n i z).symm
    · have h0 : Continuous fun _ : I => anchor n j := continuous_const
      exact h0.congr fun z => (eStrand_other n i hj hj' z).symm

theorem anchor_embed_ne_iSucc (n : ℕ) (i : Fin (n - 1)) :
    (anchor n (embed n i)).2 ≠ (anchor n (iSucc n i)).2 := fun hc =>
  embed_ne_iSucc n i (anchor_inj n (Prod.ext rfl hc))

/-- The two moving strands of $\sigma_i$ never meet at the same level point. -/
theorem eStrand_embed_ne_iSucc (n : ℕ) (i : Fin (n - 1)) (t : I) :
    eStrand n i (embed n i) t ≠ eStrand n i (iSucc n i) t := by
  intro hc
  have hf := congrArg Prod.fst hc
  rw [eStrand_embed_fst, eStrand_iSucc_fst] at hf
  have htv : ((tent t : I) : ℝ) = 0 := by linarith
  rcases tent_zero_case t htv with hz | hz
  · have hsnd := congrArg Prod.snd hc
    rw [eStrand_embed_snd, eStrand_iSucc_snd, show ((t : I) : ℝ) = 0 from hz] at hsnd
    simp only [sub_zero, one_mul, zero_mul, add_zero] at hsnd
    exact anchor_embed_ne_iSucc n i (by linarith)
  · have hsnd := congrArg Prod.snd hc
    rw [eStrand_embed_snd, eStrand_iSucc_snd, show ((t : I) : ℝ) = 1 from hz] at hsnd
    simp only [sub_self, zero_mul, one_mul, zero_add] at hsnd
    exact anchor_embed_ne_iSucc n i (by linarith)

/-- The strand `embed n i` of $\sigma_i$ never meets a vertical strand. -/
theorem eStrand_embed_ne_other (n : ℕ) (i : Fin (n - 1)) (t : I) {k : Fin n}
    (hk₁ : k ≠ embed n i) (hk₂ : k ≠ iSucc n i) :
    eStrand n i (embed n i) t ≠ eStrand n i k t := by
  intro hc
  rw [eStrand_other n i hk₁ hk₂] at hc
  have hf := congrArg Prod.fst hc
  rw [eStrand_embed_fst] at hf
  have htv : ((tent t : I) : ℝ) = 0 := by
    have h2 : (anchor n k).1 = (1 : ℝ) / 2 := rfl
    linarith
  have h1 : (anchor n (embed n i)).1 = (anchor n k).1 := by
    show (1 : ℝ) / 2 = (anchor n k).1
    linarith
  rcases tent_zero_case t htv with hz | hz
  · have hsnd := congrArg Prod.snd hc
    rw [eStrand_embed_snd, show ((t : I) : ℝ) = 0 from hz] at hsnd
    simp only [sub_zero, one_mul, zero_mul, add_zero] at hsnd
    have hp : anchor n (embed n i) = anchor n k := Prod.ext h1 hsnd
    exact hk₁ (anchor_inj n hp).symm
  · have hsnd := congrArg Prod.snd hc
    rw [eStrand_embed_snd, show ((t : I) : ℝ) = 1 from hz] at hsnd
    simp only [sub_self, zero_mul, one_mul, zero_add] at hsnd
    have h1' : (anchor n k).1 = (anchor n (iSucc n i)).1 := by
      show (anchor n k).1 = (1 : ℝ) / 2
      linarith
    have hp : anchor n k = anchor n (iSucc n i) := Prod.ext h1' hsnd.symm
    exact hk₂ (anchor_inj n hp)

/-- The strand `iSucc n i` of $\sigma_i$ never meets a vertical strand. -/
theorem eStrand_iSucc_ne_other (n : ℕ) (i : Fin (n - 1)) (t : I) {k : Fin n}
    (hk₁ : k ≠ embed n i) (hk₂ : k ≠ iSucc n i) :
    eStrand n i (iSucc n i) t ≠ eStrand n i k t := by
  intro hc
  rw [eStrand_other n i hk₁ hk₂] at hc
  have hf := congrArg Prod.fst hc
  rw [eStrand_iSucc_fst] at hf
  have htv : ((tent t : I) : ℝ) = 0 := by
    have h2 : (anchor n k).1 = (1 : ℝ) / 2 := rfl
    linarith
  have h1 : (anchor n (iSucc n i)).1 = (anchor n k).1 := by
    show (1 : ℝ) / 2 = (anchor n k).1
    linarith
  rcases tent_zero_case t htv with hz | hz
  · have hsnd := congrArg Prod.snd hc
    rw [eStrand_iSucc_snd, show ((t : I) : ℝ) = 0 from hz] at hsnd
    simp only [sub_zero, one_mul, zero_mul, add_zero] at hsnd
    have hp : anchor n (iSucc n i) = anchor n k := Prod.ext h1 hsnd
    exact hk₂ (anchor_inj n hp).symm
  · have hsnd := congrArg Prod.snd hc
    rw [eStrand_iSucc_snd, show ((t : I) : ℝ) = 1 from hz] at hsnd
    simp only [sub_self, zero_mul, one_mul, zero_add] at hsnd
    have h1' : (anchor n k).1 = (anchor n (embed n i)).1 := by
      show (anchor n k).1 = (1 : ℝ) / 2
      linarith
    have hp : anchor n k = anchor n (embed n i) := Prod.ext h1' hsnd.symm
    exact hk₁ (anchor_inj n hp)

/-- Distinct strands of $\sigma_i$ meet no level plane in the same point. -/
theorem eStrand_disjoint (n : ℕ) (i : Fin (n - 1)) (t : I) {j k : Fin n} (hjk : j ≠ k) :
    eStrand n i j t ≠ eStrand n i k t := by
  by_cases hj₁ : j = embed n i
  · subst hj₁
    by_cases hk₁ : k = iSucc n i
    · subst hk₁
      exact eStrand_embed_ne_iSucc n i t
    · exact eStrand_embed_ne_other n i t (fun hc => hjk hc.symm) hk₁
  · by_cases hj₂ : j = iSucc n i
    · subst hj₂
      by_cases hk₁ : k = embed n i
      · subst hk₁
        exact fun hc => eStrand_embed_ne_iSucc n i t hc.symm
      · exact eStrand_iSucc_ne_other n i t hk₁ (fun hc => hjk hc.symm)
    · by_cases hk₁ : k = embed n i
      · subst hk₁
        exact fun hc => eStrand_embed_ne_other n i t hjk hj₂ hc.symm
      · by_cases hk₂ : k = iSucc n i
        · subst hk₂
          exact fun hc => eStrand_iSucc_ne_other n i t hj₁ hjk hc.symm
        · rw [eStrand_other n i hj₁ hj₂, eStrand_other n i hk₁ hk₂]
          exact fun hc => hjk (anchor_inj n hc)

/-- The elementary braid $\sigma_i$: strand $i$ crosses in front of strand $i+1$,
all other strands vertical (section 2.3 of the source). -/
noncomputable def eBraid (n : ℕ) (i : Fin (n - 1)) : GeoBraid n where
  toBraidData := ⟨eStrand n i, Equiv.swap (embed n i) (iSucc n i)⟩
  cond := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro j
      show eStrand n i j 0 = anchor n j
      exact eStrand_at_zero n i j
    · intro j
      show eStrand n i j 1 = anchor n (Equiv.swap (embed n i) (iSucc n i) j)
      exact eStrand_at_one n i j
    · intro j
      show Continuous (eStrand n i j)
      exact eStrand_continuous n i j
    · intro j z
      show (eStrand n i j z).1 ∈ Icc (0 : ℝ) 1
      by_cases hj : j = embed n i
      · subst hj
        rw [eStrand_embed]
        show (1 / 2 + (1 / 4) * ((tent z : I) : ℝ)) ∈ Icc (0 : ℝ) 1
        obtain ⟨t0, t1⟩ := tent_mem z
        exact ⟨by linarith, by linarith⟩
      · by_cases hj' : j = iSucc n i
        · subst hj'
          rw [eStrand_iSucc]
          show (1 / 2 - (1 / 4) * ((tent z : I) : ℝ)) ∈ Icc (0 : ℝ) 1
          obtain ⟨t0, t1⟩ := tent_mem z
          exact ⟨by linarith, by linarith⟩
        · rw [eStrand_other n i hj hj']
          show ((anchor n j).1 : ℝ) ∈ Icc (0 : ℝ) 1
          norm_num [anchor]
    · intro t j k hjk
      show eStrand n i j t ≠ eStrand n i k t
      exact eStrand_disjoint n i t hjk

@[simp] theorem eBraid_π (n : ℕ) (i : Fin (n - 1)) :
    (eBraid n i).π = Equiv.swap (embed n i) (iSucc n i) := rfl

/-- The inverse elementary braid $\sigma_i^{-1}$ (strand $i+1$ crossing in front of
strand $i$). -/
noncomputable def eBraidInv (n : ℕ) (i : Fin (n - 1)) : GeoBraid n := braidInv (eBraid n i)

/-- The homomorphism from the free group on $n - 1$ generators to $B_n$ sending the
$i$-th generator to the class of $\sigma_i$ (section 2.3 of the source; its
surjectivity is Proposição 2.3.9 and it descends to the isomorphism of
Teorema 2.3.11). -/
noncomputable def wordBraid (n : ℕ) : FreeGroup (Fin (n - 1)) →* BraidGroup n :=
  FreeGroup.lift (fun i => braidClass (eBraid n i))

@[simp] theorem wordBraid_of (n : ℕ) (i : Fin (n - 1)) :
    wordBraid n (FreeGroup.of i) = braidClass (eBraid n i) :=
  FreeGroup.lift_apply_of

end BraidDisk


