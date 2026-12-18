-- Prove2me | solution 1 for ConstTimeSurgeryHGP.proposition_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:52:02.119199+00:00
-- url     : https://prove2.me/submissions/9f891890-94b0-421a-a91d-69b58bf44f37

import Mathlib
import Definitions.hex_b6.hex_85.Def_ConstTimeSurgeryHGP_Gadget

open ConstTimeSurgeryHGP

namespace Prop2Aux

open BasedComplex

variable {A C : BasedComplex}

lemma cone_bd_mulVec (f : ChainMap A C) (b : A.Cell → ZMod 2) (y : C.Cell → ZMod 2) :
    (cone f).bd.mulVec (Sum.elim b y : (cone f).Cell → ZMod 2) =
      (Sum.elim (A.bd.mulVec b) (f.mat.mulVec b + C.bd.mulVec y) : (cone f).Cell → ZMod 2) := by
  show (Matrix.fromBlocks A.bd 0 f.mat C.bd).mulVec (Sum.elim b y) = _
  rw [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.zero_mulVec,
    add_zero]

lemma elim_split (f : ChainMap A C) (z : (cone f).Cell → ZMod 2) :
    z = (Sum.elim (fun a => z (Sum.inl a)) (fun q => z (Sum.inr q)) : (cone f).Cell → ZMod 2) := by
  funext p; cases p <;> rfl

lemma inclVec_eq (f : ChainMap A C) (x : C.Cell → ZMod 2) :
    inclVec f x = (Sum.elim 0 x : (cone f).Cell → ZMod 2) := rfl

lemma chain_add {X : BasedComplex} {k : ℤ} {u v : X.Cell → ZMod 2} (hu : X.IsChain k u)
    (hv : X.IsChain k v) : X.IsChain k (u + v) := by
  intro p hp
  by_cases h : u p = 0
  · have : v p ≠ 0 := by simpa [h] using hp
    exact hv p this
  · exact hu p h

lemma chain_map (f : ChainMap A C) {k : ℤ} {b : A.Cell → ZMod 2} (hb : A.IsChain k b) :
    C.IsChain k (f.mat.mulVec b) := by
  intro q hq
  obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
  have h1 : f.mat q a ≠ 0 := left_ne_zero_of_mul ha
  have h2 : b a ≠ 0 := right_ne_zero_of_mul ha
  rw [f.mat_deg q a h1]
  exact hb a h2

lemma comm_mulVec (f : ChainMap A C) (b : A.Cell → ZMod 2) :
    C.bd.mulVec (f.mat.mulVec b) = f.mat.mulVec (A.bd.mulVec b) := by
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, f.comm]

/-- A chain supported in a degree with no cells vanishes. -/
lemma chain_eq_zero {X : BasedComplex} {k : ℤ} (hk : ∀ p, X.deg p ≠ k) (u : X.Cell → ZMod 2)
    (hu : X.IsChain k u) : u = 0 := by
  funext p
  by_contra h
  exact hk p (hu p h)

lemma two_add_self {X : Type} (u : X → ZMod 2) : u + u = 0 := by
  funext p; exact CharTwo.add_self_eq_zero (u p)

/-- The boundary of the direct sum acts blockwise. -/
lemma sigma_bd_mulVec {t : ℕ} (G : Fin t → BasedComplex) (v : (sigmaComplex G).Cell → ZMod 2)
    (i : Fin t) (a : (G i).Cell) :
    (sigmaComplex G).bd.mulVec v ⟨i, a⟩ = (G i).bd.mulVec (fun b => v ⟨i, b⟩) a := by
  show (Matrix.blockDiagonal' fun j => (G j).bd).mulVec v ⟨i, a⟩ = _
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.blockDiagonal'_apply_eq]
  · intro j _ hj
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hj), zero_mul]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- The summed chain map is the sum of the component maps. -/
lemma sumMap_mulVec {t : ℕ} {G : Fin t → BasedComplex} (g : ∀ i, ChainMap (G i) C)
    (v : (sigmaComplex G).Cell → ZMod 2) :
    (sumMap g).mat.mulVec v = ∑ i, (g i).mat.mulVec (fun b => v ⟨i, b⟩) := by
  funext q
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply]
  show ∑ x : (Σ i, (G i).Cell), (g x.1).mat q x.2 * v x = _
  rw [Fintype.sum_sigma]

/-- Homology of a direct sum vanishes when it vanishes for every summand. -/
lemma sigma_homologyVanishes {t : ℕ} (G : Fin t → BasedComplex) (k : ℤ)
    (h : ∀ i, (G i).HomologyVanishes k) : (sigmaComplex G).HomologyVanishes k := by
  intro u hu
  have hcyc : ∀ i, (G i).IsCycle k (fun a => u ⟨i, a⟩) := by
    intro i
    refine ⟨fun a ha => hu.1 ⟨i, a⟩ ha, ?_⟩
    funext a
    rw [← sigma_bd_mulVec]
    exact congrFun hu.2 ⟨i, a⟩
  choose v hv hvu using fun i => h i _ (hcyc i)
  refine ⟨fun p => v p.1 p.2, fun p hp => hv p.1 p.2 hp, ?_⟩
  funext ⟨i, a⟩
  rw [sigma_bd_mulVec]
  exact congrFun (hvu i) a

/-- The three parts of the homology computation that only use `H_0(A•) = H_{-1}(A•) = 0` and
that `C•` is two-term. -/
lemma generic_parts (hC : IsTwoTerm C) (f : ChainMap A C) (hA0 : A.HomologyVanishes 0)
    (hAm1 : A.HomologyVanishes (-1)) :
    InclHomologySurjective f 1 ∧ InclHomologySurjective f 0 ∧
      InclHomologyKernel f 0 (fun x => C.IsBoundary 0 x) := by
  have hCdeg : ∀ q, C.deg q = 1 ∨ C.deg q = 0 := by
    intro q; have := hC q
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using this
  have hCm1 : ∀ q, C.deg q ≠ -1 := fun q => by rcases hCdeg q with h | h <;> omega
  have hC0cyc : ∀ x : C.Cell → ZMod 2, C.IsChain 0 x → C.bd.mulVec x = 0 := by
    intro x hx
    funext p
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    refine Finset.sum_eq_zero (fun q _ => ?_)
    by_cases hq : x q = 0
    · rw [hq, mul_zero]
    · by_cases hb : C.bd p q = 0
      · rw [hb, zero_mul]
      · exfalso
        have h1 := C.bd_deg p q hb
        rw [hx q hq] at h1
        exact hCm1 p (by omega)
  refine ⟨?_, ?_, ?_⟩
  · -- surjectivity in degree 1
    intro z hz
    set a : A.Cell → ZMod 2 := fun p => z (Sum.inl p) with hadef
    set x' : C.Cell → ZMod 2 := fun q => z (Sum.inr q) with hx'def
    have hzs := elim_split f z
    have hcyc := hz.2
    rw [hzs, cone_bd_mulVec] at hcyc
    have hA : A.bd.mulVec a = 0 := by
      funext p; exact congrFun hcyc (Sum.inl p)
    have hB : f.mat.mulVec a + C.bd.mulVec x' = 0 := by
      funext q; exact congrFun hcyc (Sum.inr q)
    have ha_chain : A.IsChain 0 a := by
      intro p hp
      have := hz.1 (Sum.inl p) hp
      change A.deg p + 1 = 1 at this
      omega
    have hx'_chain : C.IsChain 1 x' := fun q hq => hz.1 (Sum.inr q) hq
    obtain ⟨b, hb, hab⟩ := hA0 a ⟨ha_chain, hA⟩
    refine ⟨x' + f.mat.mulVec b, ⟨chain_add hx'_chain (chain_map f hb), ?_⟩, ?_⟩
    · rw [Matrix.mulVec_add, comm_mulVec, ← hab, add_comm]
      exact hB
    · refine ⟨Sum.elim b 0, ?_, ?_⟩
      · intro p hp
        cases p with
        | inl p => change A.deg p + 1 = 1 + 1; have := hb p hp; omega
        | inr q => exact absurd rfl hp
      · rw [cone_bd_mulVec, Matrix.mulVec_zero, add_zero, inclVec_eq, hzs, ← hab]
        funext p
        cases p with
        | inl p =>
          show z (Sum.inl p) + 0 = a p
          rw [add_zero]
        | inr q =>
          show z (Sum.inr q) + (x' q + (f.mat.mulVec b) q) = (f.mat.mulVec b) q
          rw [← add_assoc]
          show x' q + x' q + (f.mat.mulVec b) q = (f.mat.mulVec b) q
          rw [CharTwo.add_self_eq_zero, zero_add]
  · -- surjectivity in degree 0
    intro z hz
    set a : A.Cell → ZMod 2 := fun p => z (Sum.inl p) with hadef
    set x' : C.Cell → ZMod 2 := fun q => z (Sum.inr q) with hx'def
    have hzs := elim_split f z
    have hcyc := hz.2
    rw [hzs, cone_bd_mulVec] at hcyc
    have hA : A.bd.mulVec a = 0 := by
      funext p; exact congrFun hcyc (Sum.inl p)
    have ha_chain : A.IsChain (-1) a := by
      intro p hp
      have := hz.1 (Sum.inl p) hp
      change A.deg p + 1 = 0 at this
      omega
    have hx'_chain : C.IsChain 0 x' := fun q hq => hz.1 (Sum.inr q) hq
    obtain ⟨b, hb, hab⟩ := hAm1 a ⟨ha_chain, hA⟩
    have hb0 : A.IsChain 0 b := fun p hp => by have := hb p hp; omega
    have hgb : C.IsChain 0 (f.mat.mulVec b) := chain_map f hb0
    refine ⟨x' + f.mat.mulVec b, ⟨chain_add hx'_chain hgb, hC0cyc _ (chain_add hx'_chain hgb)⟩, ?_⟩
    refine ⟨Sum.elim b 0, ?_, ?_⟩
    · intro p hp
      cases p with
      | inl p =>
        change A.deg p + 1 = 0 + 1
        have := hb p hp
        omega
      | inr q => exact absurd rfl hp
    · rw [cone_bd_mulVec, Matrix.mulVec_zero, add_zero, inclVec_eq, hzs, ← hab]
      funext p
      cases p with
      | inl p =>
        show z (Sum.inl p) + 0 = a p
        rw [add_zero]
      | inr q =>
        show z (Sum.inr q) + (x' q + (f.mat.mulVec b) q) = (f.mat.mulVec b) q
        rw [← add_assoc]
        show x' q + x' q + (f.mat.mulVec b) q = (f.mat.mulVec b) q
        rw [CharTwo.add_self_eq_zero, zero_add]
  · -- kernel in degree 0
    intro x hx
    constructor
    · rintro ⟨w, hw, hwx⟩
      have hws := elim_split f w
      set b : A.Cell → ZMod 2 := fun p => w (Sum.inl p) with hbdef
      set y : C.Cell → ZMod 2 := fun q => w (Sum.inr q) with hydef
      have hb_chain : A.IsChain 0 b := by
        intro p hp
        have := hw (Sum.inl p) hp
        change A.deg p + 1 = 0 + 1 at this
        omega
      have hy_chain : C.IsChain 1 y := by
        intro q hq
        have := hw (Sum.inr q) hq
        change C.deg q = 0 + 1 at this
        omega
      rw [hws, cone_bd_mulVec, inclVec_eq] at hwx
      have hbcyc : A.bd.mulVec b = 0 := by
        funext p; exact (congrFun hwx (Sum.inl p)).symm
      have hxb : x = f.mat.mulVec b + C.bd.mulVec y := by
        funext q; exact congrFun hwx (Sum.inr q)
      obtain ⟨b', hb', hbb'⟩ := hA0 b ⟨hb_chain, hbcyc⟩
      have hb'1 : A.IsChain 1 b' := fun p hp => by have := hb' p hp; omega
      refine ⟨f.mat.mulVec b' + y, ?_, ?_⟩
      · intro q hq
        have := chain_add (chain_map f hb'1) hy_chain q hq
        omega
      · rw [Matrix.mulVec_add, comm_mulVec, ← hbb', hxb]
    · rintro ⟨y, hy, hxy⟩
      refine ⟨Sum.elim 0 y, ?_, ?_⟩
      · intro p hp
        cases p with
        | inl p => exact absurd rfl hp
        | inr q => exact hy q hp
      · rw [cone_bd_mulVec, inclVec_eq, Matrix.mulVec_zero, Matrix.mulVec_zero, zero_add, hxy]

end Prop2Aux

open Prop2Aux in
/-- Proposition 2 (arXiv:2603.02157v1, p. 13): for linearly independent `c_1, …, c_t ∈ ker ∂_C`
and three-term gadgets `g[i] : G[i]• → C•` with gadget conditions 2 and 3 for `L = c_i`, the
inclusion `C• ⊆ cone(ḡ)`, `ḡ = Σ_i g′[i]`, induces `H_0(C•) ≅ H_0(cone(ḡ))` and a surjection
`H_1(C•) → H_1(cone(ḡ))` with kernel `span{c_1, …, c_t}`. -/
theorem solution {C : BasedComplex} (hC : IsTwoTerm C) {t : ℕ}
    (c : Fin t → C.Cell → ZMod 2) (hc : ∀ i, C.IsCycle 1 (c i))
    (hli : LinearIndependent (ZMod 2) c) {G : Fin t → BasedComplex}
    (g : ∀ i, ChainMap (G i) C) (hG : ∀ i, IsThreeTerm (G i)) (h2 : ∀ i, GadgetCond2 (G i))
    (h3 : ∀ i, GadgetCond3 (g i) (c i)) :
    (InclHomologySurjective (sumMap g) 0 ∧
        InclHomologyKernel (sumMap g) 0 (fun x => C.IsBoundary 0 x)) ∧
      (InclHomologySurjective (sumMap g) 1 ∧
        InclHomologyKernel (sumMap g) 1
          (fun x => ∃ s : Fin t → ZMod 2, C.IsBoundary 1 (x + ∑ i, s i • c i))) := by
  have hA0 : (sigmaComplex G).HomologyVanishes 0 :=
    sigma_homologyVanishes G 0 fun i => (h2 i).1
  have hAm1 : (sigmaComplex G).HomologyVanishes (-1) :=
    sigma_homologyVanishes G (-1) fun i => (h2 i).2
  obtain ⟨hS1, hS0, hK0⟩ := generic_parts hC (sumMap g) hA0 hAm1
  have hCdeg : ∀ q, C.deg q = 1 ∨ C.deg q = 0 := by
    intro q; have := hC q
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using this
  -- the all-ones vectors of the gadgets
  have hones_chain : ∀ i, (G i).IsChain 1 ((G i).onesAt 1) := by
    intro i a ha
    unfold BasedComplex.onesAt at ha
    by_contra h
    exact ha (if_neg h)
  have hones_cyc : ∀ i, (G i).bd.mulVec ((G i).onesAt 1) = 0 := fun i =>
    ((h3 i).2.1 ((G i).onesAt 1) (hones_chain i)).mpr (Or.inr rfl)
  have hgones : ∀ i, (g i).mat.mulVec ((G i).onesAt 1) = c i := fun i => (h3 i).2.2
  refine ⟨⟨hS0, hK0⟩, hS1, ?_⟩
  -- kernel in degree 1
  intro x hx
  constructor
  · rintro ⟨w, hw, hwx⟩
    have hws := elim_split (sumMap g) w
    set b : (sigmaComplex G).Cell → ZMod 2 := fun p => w (Sum.inl p) with hbdef
    set y : C.Cell → ZMod 2 := fun q => w (Sum.inr q) with hydef
    have hb_chain : (sigmaComplex G).IsChain 1 b := by
      intro p hp
      have := hw (Sum.inl p) hp
      change (sigmaComplex G).deg p + 1 = 1 + 1 at this
      omega
    have hy0 : y = 0 := chain_eq_zero (k := 1 + 1) (fun q => by have := hCdeg q; omega) y
      (fun q hq => hw (Sum.inr q) hq)
    rw [hws, cone_bd_mulVec, inclVec_eq, hy0, Matrix.mulVec_zero, add_zero] at hwx
    have hbcyc : (sigmaComplex G).bd.mulVec b = 0 := by
      funext p; exact (congrFun hwx (Sum.inl p)).symm
    have hxb : x = (sumMap g).mat.mulVec b := by
      funext q; exact congrFun hwx (Sum.inr q)
    -- each block of `b` is `0` or the all-ones vector
    have hblock : ∀ i, (fun a => b ⟨i, a⟩) = 0 ∨ (fun a => b ⟨i, a⟩) = (G i).onesAt 1 := by
      intro i
      refine ((h3 i).2.1 _ (fun a ha => hb_chain ⟨i, a⟩ ha)).mp ?_
      funext a
      rw [← sigma_bd_mulVec]
      exact congrFun hbcyc ⟨i, a⟩
    classical
    let s : Fin t → ZMod 2 := fun i => if (fun a => b ⟨i, a⟩) = 0 then 0 else 1
    have hs : ∀ i, (g i).mat.mulVec (fun a => b ⟨i, a⟩) = s i • c i := by
      intro i
      by_cases h0 : (fun a => b ⟨i, a⟩) = 0
      · simp only [s, if_pos h0, zero_smul]
        rw [h0, Matrix.mulVec_zero]
      · simp only [s, if_neg h0, one_smul]
        rcases hblock i with h | h
        · exact absurd h h0
        · rw [h, hgones]
    refine ⟨s, 0, fun _ h => (h rfl).elim, ?_⟩
    rw [hxb, sumMap_mulVec, Matrix.mulVec_zero]
    simp only [hs]
    exact two_add_self _
  · rintro ⟨s, y, hy, hxy⟩
    have hy0 : y = 0 := chain_eq_zero (k := 1 + 1) (fun q => by have := hCdeg q; omega) y hy
    rw [hy0, Matrix.mulVec_zero] at hxy
    have hxs : x = ∑ i, s i • c i := by
      have : x + ∑ i, s i • c i + ∑ i, s i • c i = ∑ i, s i • c i := by rw [hxy, zero_add]
      rwa [add_assoc, two_add_self, add_zero] at this
    let B : (sigmaComplex G).Cell → ZMod 2 := fun p => s p.1 * (G p.1).onesAt 1 p.2
    refine ⟨Sum.elim B 0, ?_, ?_⟩
    · intro p hp
      cases p with
      | inl p =>
        change (G p.1).deg p.2 + 1 = 1 + 1
        have hne : (G p.1).onesAt 1 p.2 ≠ 0 := right_ne_zero_of_mul hp
        have := hones_chain p.1 p.2 hne
        omega
      | inr q => exact absurd rfl hp
    · have hBblock : ∀ i, (fun a => B ⟨i, a⟩) = s i • (G i).onesAt 1 := by
        intro i; funext a; simp [B]
      have hbdB : (sigmaComplex G).bd.mulVec B = 0 := by
        funext ⟨i, a⟩
        rw [sigma_bd_mulVec, hBblock, Matrix.mulVec_smul, hones_cyc, smul_zero]
        rfl
      rw [cone_bd_mulVec, Matrix.mulVec_zero, add_zero, inclVec_eq, hbdB, sumMap_mulVec, hxs]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hBblock, Matrix.mulVec_smul, hgones]
