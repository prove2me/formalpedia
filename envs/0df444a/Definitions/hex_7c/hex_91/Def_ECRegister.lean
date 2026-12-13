-- Prove2me | Definitions.hex_7c.hex_91.Def_ECRegister
-- name    : ECRegister
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T17:45:18.674072+00:00
-- url     : https://prove2.me/theorems/7c911bbe-59d4-54c9-9297-7ccd57a242dd
-- title:
--   Fixed-weight mask channels and Bell outputs
-- statement:
--   An ordered list of Weyl systems defines one combined register. The fixed-weight mask law is compared with the Bernoulli law uniformly over tensor powers. For a Bell input, the joint output is diagonal in a common readout basis, with a support that can be counted exactly.
-- source:
--   Jinzhao Wang, Entanglement cost is extensively nonadditive, manuscript, Theorems 2 and 3 (p. 3), 8 (p. 11) and 9 (p. 13). Supporting Lean modules include EntanglementCost.Catalogue.Concatenate, EntanglementCost.Catalogue.Ordered, EntanglementCost.MaskLaw, EntanglementCost.Masks, EntanglementCost.MaskWords. Channel lemmas adapted from J. Wang, Non-additivity-of-Classical-Capacities (54be0dc) and Holevo-Additivity-Gap (635aa93).

import Definitions.hex_d7.hex_5a.Def_ECDilation
import Definitions.hex_5f.hex_97.Def_ECProfiles
import Definitions.hex_d4.hex_10.Def_DVContact
import Mathlib.Logic.Equiv.Fintype

/- EntanglementCost.Catalogue.Concatenate -/
section
/-!
# Concatenating two Weyl systems

A word of length m + n acts by the tensor product of its first m
and last n coordinates. This keeps the original site order even when
the final blocks of the catalogue are shorter.
-/
noncomputable section
namespace EntanglementCost.Catalogue
open Nonadditivity PhysicalSprinkling DeterministicCatalogue Finset
open scoped Matrix Kronecker
variable {m n p : ℕ} [Fact p.Prime] {D E : Type} [Fintype D] [Fintype E]
  [DecidableEq D] [DecidableEq E]

def cut (m n : ℕ) (X : Type) : (Fin (m+n) → X) ≃ (Fin m → X) × (Fin n → X) :=
  ((finSumFinEquiv (m:=m) (n:=n)).symm.arrowCongr (Equiv.refl X)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

omit [Fact p.Prime] [DecidableEq D] [DecidableEq E] in
theorem multi_orth (R : (Fin m → ZMod p) → Matrix D D ℂ)
    (S : (Fin n → ZMod p) → Matrix E E ℂ)
    (r : ∀ x y, ((R x)ᴴ * R y).trace = if x = y then (Fintype.card D:ℂ) else 0)
    (s : ∀ x y, ((S x)ᴴ * S y).trace = if x = y then (Fintype.card E:ℂ) else 0)
    (x y : Fin (m+n) → ZMod p) :
    let f := cut m n (ZMod p)
    let M := fun z => R (f z).1 ⊗ₖ S (f z).2
    ((M x)ᴴ * M y).trace = if x = y then (Fintype.card (D × E):ℂ) else 0 := by
  intro f M
  have eq : (f x).2 = (f y).2 ∧ (f x).1 = (f y).1 ↔ x = y :=
    and_comm.trans (Prod.ext_iff.symm.trans f.injective.eq_iff)
  simp only [M,Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,Matrix.trace_kronecker,
    r,s,ite_mul,mul_ite,zero_mul,mul_zero,← ite_and,eq,Fintype.card_prod,Nat.cast_mul]

variable (R : System p m D) (S : System p n E)

def concatenate : System p (m+n) (D × E) where
  U x := BellTensor.tensorUnitary (R.U (cut m n _ x).1) (S.U (cut m n _ x).2)
  W x := R.W (cut m n _ x).1 ⊗ₖ S.W (cut m n _ x).2
  card := by
    rw [Fintype.card_congr (cut m n (ZMod p)),Fintype.card_prod,R.card,S.card,
      Fintype.card_prod,mul_pow]
  orth := multi_orth R.W S.W R.orth S.orth
  conj x y := by
    let f := cut m n (ZMod p)
    have dot : ∑ i, x i*y i =
        (∑ i, (f x).1 i * (f y).1 i) + ∑ i, (f x).2 i * (f y).2 i := by
      rw [← finSumFinEquiv.sum_comp (fun i => x i * y i),Fintype.sum_sum_type]
      rfl
    simp only [BellTensor.tensorUnitary,Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul,R.conj,S.conj,Matrix.smul_kronecker,Matrix.kronecker_smul,
      smul_smul,dot,AddChar.map_add_eq_mul]
    rw [mul_comm]
  mul x y := by
    let f := cut m n (ZMod p)
    obtain ⟨a,ha,ea⟩ := R.mul (f x).1 (f y).1
    obtain ⟨b,hb,eb⟩ := S.mul (f x).2 (f y).2
    refine ⟨a*b,by rw [map_mul,ha,hb,mul_one],?_⟩
    simp only [BellTensor.tensorUnitary,← Matrix.mul_kronecker_mul]
    rw [ea,eb,Matrix.smul_kronecker,Matrix.kronecker_smul,smul_smul]
    rfl

end EntanglementCost.Catalogue
end
end

/- EntanglementCost.Catalogue.Ordered -/
section
/-! The list of all forms, in catalogue order, followed by the padding pairs.
The construction uses the same Weyl representatives as the capacity theorem. -/
noncomputable section
namespace EntanglementCost.Catalogue
open Nonadditivity PhysicalSprinkling DeterministicCatalogue
open scoped Matrix Kronecker

structure Register (p : ℕ) [Fact p.Prime] where
  width : ℕ
  D : Type
  [finite : Fintype D]
  [dec : DecidableEq D]
  [inh : Nonempty D]
  S : System p width D
  adj : ∀ v, (S.U v : Matrix D D ℂ)ᴴ = S.U (-v)
  orth : ∀ x y, ((S.U x : Matrix D D ℂ)ᴴ * S.U y).trace =
    if x = y then (Fintype.card D:ℂ) else 0

attribute [instance] Register.finite Register.dec Register.inh

variable {p : ℕ} [Fact p.Prime]

def vacuum (p : ℕ) [Fact p.Prime] : Register p where
  width := 0
  D := Unit
  S := {
    U := fun _ => 1
    W := fun _ => 1
    card := by simp
    orth := fun x y => by simp [Subsingleton.elim x y]
    conj := fun _ _ => by simp
    mul := fun _ _ => ⟨1,by simp,by simp⟩ }
  adj := by intro; simp
  orth := fun x y => by simp [Subsingleton.elim x y]

def single (a : WeylBlock p) (two : (2 : ZMod p) ≠ 0) : Register p where
  width := a.size
  D := Fin (p^(a.size/2))
  S := a.system two
  adj x := by
    let e := DualMask.dual a.bilinear a.nondegenerate
    change ((a.weyl two).W (-e x))ᴴ = (a.weyl two).W (-e (-x))
    rw [← (a.weyl two).adjoint,map_neg]
  orth := Dilation.displacement_orthogonal a.bilinear (ChartCore.matrix_isAlt _ two)
    a.nondegenerate (a.weyl two)

def appendBlock (R T : Register p) : Register p where
  width := R.width + T.width
  D := R.D × T.D
  S := concatenate R.S T.S
  adj x := by
    simp only [concatenate,BellTensor.tensorUnitary,Matrix.conjTranspose_kronecker,
      R.adj,T.adj]
    rfl
  orth x y := by
    exact multi_orth (p:=p) (m:=R.width) (n:=T.width) (D:=R.D) (E:=T.D)
      (fun z => (R.S.U z).val) (fun z => (T.S.U z).val) R.orth T.orth x y

def assemble (two : (2 : ZMod p) ≠ 0) : List (WeylBlock p) → Register p
  | [] => vacuum p
  | a :: xs => appendBlock (single a two) (assemble two xs)

theorem assemble_width (two : (2 : ZMod p) ≠ 0) (xs : List (WeylBlock p)) :
    (assemble two xs).width = (xs.map WeylBlock.size).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change a.size + (assemble two xs).width = _
    simp [ih]

theorem ordered_width (two : (2 : ZMod p) ≠ 0) (H : ℕ) :
    (assemble two (orderedBlocks p H)).width = 2*H :=
  (assemble_width _ _).trans (ordered_size _ _)

end EntanglementCost.Catalogue
end
end

/- EntanglementCost.MaskLaw -/
section
/-! Uniform probability on the masks of a prescribed size. -/
noncomputable section
namespace EntanglementCost.Masks
open Finset
variable {m : ℕ}

abbrev Mask (m : ℕ) := Fin m → Bool

def sites (b : Mask m) := univ.filter fun i => b i = true

def layer (m w : ℕ) := univ.filter fun b : Mask m => (sites b).card = w

def law (w : ℕ) (b : Mask m) : ℝ :=
  if (sites b).card = w then ((layer m w).card : ℝ)⁻¹ else 0

/-- A test with at most L change per coordinate on nested masks. -/
def NestedBound (L : ℝ) (f : Mask m → ℝ) : Prop :=
  ∀ b c, sites b ⊆ sites c → |f c - f b| ≤ ((sites c).card - ((sites b).card:ℝ))*L

/-- Coordinatewise control, with the other channel uses held fixed. -/
def OnWords {n : ℕ} (L : ℝ) (f : (Fin n → Mask m) → ℝ) : Prop :=
  ∀ (b : Fin n → Mask m) (i : Fin n), NestedBound L fun a => f (Function.update b i a)

end EntanglementCost.Masks
end
end

/- EntanglementCost.Masks -/
section
/-!
# Coupling masks of different sizes (Lemma 6)

The positions of the ones are permuted uniformly. Conditional on a
weight, every permutation-invariant law agrees on the orbit average.
The second moment around the desired weight includes the rounding
error. This yields the square-root loss in the paper.
-/

noncomputable section
namespace EntanglementCost.Masks
open Nonadditivity MaskDerivative Finset Equiv

variable {m w : ℕ}
theorem nonneg (w : ℕ) (b : Mask m) : 0 ≤ law w b := by unfold law; split <;> positivity

theorem layer_pos (hw : w ≤ m) : 0 < (layer m w).card := by
  have h : w ≤ (univ : Finset (Fin m)).card := by simpa using hw
  obtain ⟨s,_,hs⟩ := exists_subset_card_eq h
  let b (i : Fin m) := decide (i ∈ s)
  have hb : sites b = s := by ext; simp [sites,b]
  exact card_pos.mpr ⟨b,by simp [layer,hb,hs]⟩

theorem total (hw : w ≤ m) : ∑ b : Mask m, law w b = 1 := by
  unfold law
  rw [← sum_filter, sum_const,nsmul_eq_mul]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (layer_pos hw).ne')

theorem sites_relabel (b : Mask m) (π : Perm (Fin m)) :
    sites (b ∘ π.symm) = (sites b).map π.toEmbedding := by
  ext i
  simp only [sites,mem_filter,mem_univ,true_and,mem_map,Function.comp_apply,coe_toEmbedding]
  constructor
  · intro h
    exact ⟨π.symm i,h,π.apply_symm_apply i⟩
  · rintro ⟨j,hj,rfl⟩
    simpa

theorem mask_equiv (b c : Mask m) (h : (sites b).card = (sites c).card) :
    ∃ π : Perm (Fin m), b ∘ π = c := by
  obtain ⟨π,hπ⟩ := Perm.exists_map_finset_eq _ _ h
  refine ⟨π.symm,?_⟩
  have e := (sites_relabel b π).trans hπ
  funext i
  have hmem : i ∈ sites (b ∘ π.symm) ↔ i ∈ sites c := by rw [e]
  simpa [sites] using hmem

def sym (f : Mask m → ℝ) (b : Mask m) :=
  (∑ π : Perm (Fin m), f (b ∘ π)) / Fintype.card (Perm (Fin m))

theorem sym_eq (f : Mask m → ℝ) (b c : Mask m) (h : (sites b).card = (sites c).card) :
    sym f b = sym f c := by
  obtain ⟨π,rfl⟩ := mask_equiv b c h
  unfold sym
  congr 1
  exact ((Equiv.sum_comp (Equiv.mulLeft π) (fun τ : Perm (Fin m) => f (b ∘ τ)))).symm

theorem invariant (f p : Mask m → ℝ) (h : ∀ b (π : Perm (Fin m)), p (b ∘ π) = p b) :
    ∑ b, p b * sym f b = ∑ b, p b * f b := by
  have eq (π : Perm (Fin m)) : ∑ b, p b * f (b ∘ π) = ∑ b, p b * f b := by
    let e : Mask m ≃ Mask m := ⟨(· ∘ π),(· ∘ π.symm),by intro b; ext; simp,by intro b; ext; simp⟩
    have he := e.sum_comp (fun b => p b*f b)
    simpa only [e,Equiv.coe_fn_mk,h] using he
  unfold sym
  simp only [← mul_div_assoc,← Finset.sum_div, Finset.mul_sum]
  rw [sum_comm]
  simp only [eq,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _
    (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := Perm (Fin m))) : (Fintype.card (Perm (Fin m)):ℝ) ≠ 0)]

theorem layer_eq (hw : w ≤ m) (f : Mask m → ℝ) {c : Mask m} (hc : (sites c).card = w) :
    ∑ b, law w b * f b = sym f c := by
  have inv (b : Mask m) (π : Perm (Fin m)) : law w (b ∘ π) = law w b := by
    have h := sites_relabel b π.symm
    simp only [Equiv.symm_symm] at h
    rw [law,law,h,card_map]
  rw [← invariant f _ inv]
  calc
    _ = ∑ b, law w b * sym f c := by
      refine sum_congr rfl fun b _ => ?_
      by_cases hh : (sites b).card = w
      · rw [sym_eq f b c (hh.trans hc.symm)]
      · simp [law,hh]
    _ = _ := by rw [← Finset.sum_mul, total hw,one_mul]

theorem layer_distance (hw : w ≤ m) {L : ℝ} {f : Mask m → ℝ} (hf : NestedBound L f)
    (b : Mask m) :
    |(∑ c, law w c*f c) - sym f b| ≤ |(w:ℝ)-MaskCounts.count b| * L := by
  obtain ⟨s,hs,he⟩ : ∃ s : Finset (Fin m), s.card = w ∧ (sites b ⊆ s ∨ s ⊆ sites b) := by
    rcases le_total w (sites b).card with ht | ht
    · obtain ⟨s,hsub,hs⟩ := exists_subset_card_eq ht
      exact ⟨s,hs,Or.inr hsub⟩
    · obtain ⟨s,ha,_,hs⟩ := exists_subsuperset_card_eq (subset_univ (sites b)) ht (by simpa using hw)
      exact ⟨s,hs,Or.inl ha⟩
  let c (i : Fin m) := decide (i ∈ s)
  have hc : sites c = s := by ext; simp [sites,c]
  rw [layer_eq hw f (hc ▸ hs : (sites c).card = w),MaskCounts.count_eq_card]
  let d := |(w:ℝ)-((sites b).card:ℝ)| * L
  have heach (π : Perm (Fin m)) : |f (c ∘ π) - f (b ∘ π)| ≤ d := by
    have relabel (x : Mask m) : sites (x ∘ π) = (sites x).map π.symm.toEmbedding :=
      sites_relabel x π.symm
    rcases he with he|he
    · have ht := hf (b ∘ π) (c ∘ π) (by rw [relabel,relabel,hc]; exact map_subset_map.mpr he)
      rw [relabel,relabel,card_map,card_map,hc,hs] at ht
      unfold d
      rwa [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr ((card_le_card he).trans_eq hs)))]
    · have ht := hf (c ∘ π) (b ∘ π) (by rw [relabel,relabel,hc]; exact map_subset_map.mpr he)
      rw [relabel,relabel,card_map,card_map,hc,hs] at ht
      unfold d
      rwa [abs_sub_comm (f _), abs_sub_comm (w:ℝ),
        abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (hs.symm.le.trans (card_le_card he))))]
  unfold sym
  rw [← sub_div, ← sum_sub_distrib, abs_div, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Perm (Fin m))))]
  apply (div_le_iff₀ (by positivity)).mpr
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun π _ => heach π)).trans_eq ?_)
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]
  rfl

theorem bern_nonneg {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (b : Mask m) :
    0 ≤ Tilt.maskMass t b :=
  Finset.prod_nonneg fun _ _ => by split; exact ht.1; exact sub_nonneg.mpr ht.2

theorem bern_total (m : ℕ) (t : ℝ) : ∑ b : Mask m, Tilt.maskMass t b = 1 :=
  MaskCounts.normalized t

theorem deviation {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hround : |(w:ℝ)-m*t| ≤ 1) :
    ∑ b : Mask m, Tilt.maskMass t b * |(w:ℝ)-MaskCounts.count b| ≤ Real.sqrt (m/4+1) := by
  let q := Tilt.maskMass (m:=m) t
  let d (b : Mask m) := (w:ℝ)-MaskCounts.count b
  let u := ∑ b, q b * |d b|
  have hs : ∑ b, q b = 1 := bern_total m t
  have h₁ : ∑ b, q b * MaskCounts.count b = m*t := MaskCounts.first t
  have h₂ : ∑ b, q b * (MaskCounts.count b-m*t)^2 = m*t*(1-t) := MaskCounts.variance t
  have h : ∑ b, q b * (d b)^2 = m*t*(1-t)+((w:ℝ)-m*t)^2 := by
    have ex (b : Mask m) : q b * (d b)^2 =
        q b * (MaskCounts.count b-m*t)^2 + q b * MaskCounts.count b * (2*(m*t-w))
          + q b * ((w:ℝ)^2-(m*t)^2) := by unfold d; ring
    simp_rw [ex]
    rw [sum_add_distrib,sum_add_distrib,h₂,← sum_mul,← sum_mul,h₁,hs]
    ring
  have hv : 0 ≤ ∑ b, q b * (|d b|-u)^2 :=
    sum_nonneg fun b _ => mul_nonneg (bern_nonneg ht b) (sq_nonneg _)
  have split (b : Mask m) : q b * (|d b|-u)^2 =
      q b * (d b)^2 - q b * |d b| * (2*u) + q b * u^2 := by
    rw [sub_sq,sq_abs]; ring
  simp_rw [split] at hv
  rw [sum_add_distrib,sum_sub_distrib,h,← sum_mul,← sum_mul,hs] at hv
  change 0 ≤ (m:ℝ)*t*(1-t)+((w:ℝ)-m*t)^2-u*(2*u)+1*u^2 at hv
  change u ≤ _
  have hu : 0 ≤ u := sum_nonneg fun b _ => mul_nonneg (bern_nonneg ht b) (abs_nonneg _)
  apply (sq_le_sq₀ hu (by positivity : 0 ≤ Real.sqrt ((m:ℝ)/4+1))).mp
  rw [Real.sq_sqrt (by positivity)]
  have hw := pow_le_pow_left₀ (abs_nonneg _) hround 2
  rw [sq_abs,one_pow] at hw
  linarith only [hv,hw,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (sq_nonneg (t-1/2))]

/-- The cost of conditioning on an exact weight, including the rounding error. -/
theorem couple {t L : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (hL : 0 ≤ L)
    (hw : w ≤ m) (hround : |(w:ℝ)-m*t| ≤ 1)
    (f : Mask m → ℝ) (hf : NestedBound L f) :
    |(∑ b, law w b * f b) - ∑ b, Tilt.maskMass t b * f b| ≤
      Real.sqrt (m/4+1) * L := by
  have inv (b : Mask m) (π : Perm (Fin m)) :
      Tilt.maskMass t (b ∘ π) = Tilt.maskMass t b :=
    Equiv.prod_comp π (fun i => bit t (b i))
  let d := ∑ b, law w b * f b
  rw [← invariant f _ inv]
  have hd : d = ∑ b : Mask m, Tilt.maskMass t b * d := by rw [← sum_mul,bern_total,one_mul]
  change |d - _| ≤ _
  rw [hd, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ b : Mask m, Tilt.maskMass t b * (|(w:ℝ)-MaskCounts.count b| * L) := by
      refine sum_le_sum fun b _ => ?_
      rw [← mul_sub,abs_mul,abs_of_nonneg (bern_nonneg ht b)]
      exact mul_le_mul_of_nonneg_left (layer_distance hw hf b) (bern_nonneg ht b)
    _ ≤ _ := by
      simp only [← mul_assoc, ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (deviation ht hround) hL

end EntanglementCost.Masks
end
end

/- EntanglementCost.MaskWords -/
section
/-!
# Changing the mask law for any number of uses

No independence of the observable is assumed. In the channel application
the input can be entangled across all uses.
-/
noncomputable section
namespace EntanglementCost.Masks
open Nonadditivity Finset
variable {m w n : ℕ}

private theorem avg {ι : Type} [Fintype ι] (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (f g : ι → ℝ) {d : ℝ} (h : ∀ i, |f i - g i| ≤ d) :
    |(∑ i, p i * f i) - ∑ i, p i * g i| ≤ d := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, p i*d := sum_le_sum fun i _ => by
      rw [← mul_sub,abs_mul,abs_of_nonneg (hp i)]
      exact mul_le_mul_of_nonneg_left (h i) (hp i)
    _ = _ := by rw [← sum_mul,hs,one_mul]

private def mean (p : Mask m → ℝ) (f : (Fin n → Mask m) → ℝ) :=
  ∑ b : Fin n → Mask m, (∏ i, p (b i)) * f b

private theorem step (p : Mask m → ℝ) (f : (Fin (n+1) → Mask m) → ℝ) :
    mean p f = ∑ a, p a * mean p (fun b => f (Fin.cons a b)) := by
  unfold mean
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Mask m)).sum_comp,
    Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  change (∏ i, p (Fin.cons (α:=fun _ : Fin (n+1) => Mask m) a b i)) * f (Fin.cons a b) = _
  simp only [Fin.prod_univ_succ, Fin.cons_zero,Fin.cons_succ,mul_assoc]

theorem couple_words {t L : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (hL : 0 ≤ L)
    (hw : w ≤ m) (hround : |(w:ℝ)-m*t| ≤ 1)
    (f : (Fin n → Mask m) → ℝ) (hf : OnWords L f) :
    |(∑ b, (∏ i, law w (b i)) * f b) -
      ∑ b, (∏ i, Tilt.maskMass t (b i)) * f b| ≤ n * (Real.sqrt (m/4+1) * L) := by
  let q := Tilt.maskMass (m:=m) t
  let d := Real.sqrt ((m:ℝ)/4+1) * L
  change |mean (law w) f - mean q f| ≤ (n:ℝ) * d
  induction n with
  | zero => simp [mean]
  | succ n ih =>
    have tail (a : Mask m) : OnWords L (fun b : Fin n → Mask m => f (Fin.cons a b)) := by
      intro b i
      simpa only [← Fin.cons_update] using hf (Fin.cons a b) i.succ
    let g (a : Mask m) := mean q (fun b : Fin n → Mask m => f (Fin.cons a b))
    have first (b : Fin n → Mask m) :
        NestedBound L (fun a => f (Fin.cons a b)) := by
      simpa only [Fin.update_cons_zero] using hf (Fin.cons (fun _ => false) b) 0
    have hg : NestedBound L g := by
      intro a a' h
      let p (b : Fin n → Mask m) := ∏ i, q (b i)
      have hs : ∑ b, p b = 1 := by
        unfold p q
        rw [← Fintype.prod_sum]
        simp [bern_total]
      exact avg p (fun b => prod_nonneg fun i _ => bern_nonneg ht (b i)) hs
        (fun b => f (Fin.cons a' b)) (fun b => f (Fin.cons a b))
        (fun b => first b a a' h)
    rw [step, step, Nat.cast_succ,add_mul,one_mul]
    refine (abs_sub_le _ (∑ a, law w a * g a) _).trans (add_le_add ?_ (couple ht hL hw hround g hg))
    exact avg _ (nonneg w) (total hw) _ g (fun a => ih _ (tail a))

end EntanglementCost.Masks
end
end

/- EntanglementCost.MaskDeficit -/
section
/-!
# The fixed-size estimate on a physical input

The flat mask acts on all coordinates of the joint system. Holding
the other uses fixed does not require factoring the quantum state.
-/
noncomputable section
namespace EntanglementCost.Masks
open Nonadditivity ChartPresentation Finset
variable {p m n w : ℕ}

private def flat := (reshape Bool n m).symm

private theorem flat_at (a : Fin n → Mask m) (j : Fin n) (i : Fin m) :
    flat a (finProdFinEquiv (j,i)) = a j i :=
  congrFun (congrFun ((reshape Bool n m).apply_symm_apply a) j) i

private theorem count (a : Fin n → Mask m) :
    MaskCounts.count (flat a) = ∑ j, MaskCounts.count (a j) := by
  unfold MaskCounts.count
  rw [← finProdFinEquiv.sum_comp (fun i => MaskCounts.indicator i (flat a)), Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  simp [MaskCounts.indicator,flat_at]

private theorem words {f : Mask (n*m) → ℝ} {L : ℝ} (hf : NestedBound L f) :
    OnWords L (fun a : Fin n → Mask m => f (flat a)) := by
  intro a j b c h
  let B := Function.update a j b
  let C := Function.update a j c
  have incl : sites (flat B) ⊆ sites (flat C) := by
    intro x hx
    obtain ⟨⟨k,i⟩,rfl⟩ := finProdFinEquiv.surjective x
    by_cases hk : k = j
    · subst k
      have hi : i ∈ sites b := by simpa [sites,flat_at,B] using hx
      simpa [sites,flat_at,C] using h hi
    · simpa [sites,flat_at,B,C,Function.update_of_ne hk] using hx
  have eq : MaskCounts.count (flat C) - MaskCounts.count (flat B) =
      MaskCounts.count c - MaskCounts.count b := by
    rw [count,count,← sum_sub_distrib,sum_eq_single j]
    · simp [B,C]
    · intro i _ hij
      simp [B,C,Function.update_of_ne hij]
    · simp
  simp only [MaskCounts.count_eq_card] at eq
  have ht := hf (flat B) (flat C) incl
  unfold sites at ht
  rw [eq] at ht
  exact ht

variable [NeZero p] {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
open Entropy PhysicalSprinkling

theorem nested (S : System p m d) (ρ : DensityMatrix d) :
    NestedBound (Real.log p) (deficit S ρ) := by
  intro b c h
  have hs := MaskLipschitz.nested S.U S.W S.card S.orth S.conj ρ
    (PhysicalSprinkling.sites b) (PhysicalSprinkling.sites c) h
  let A := fun x => (state S ρ (bits x)).vonNeumann
  change 0 ≤ A (PhysicalSprinkling.sites b)-A (PhysicalSprinkling.sites c) ∧
    A (PhysicalSprinkling.sites b)-A (PhysicalSprinkling.sites c) ≤ _ at hs
  dsimp only [A] at hs
  simp only [bits_sites] at hs
  have incl : PhysicalSprinkling.sites b ⊆ PhysicalSprinkling.sites c := h
  rw [Nat.cast_sub (card_le_card incl)] at hs
  unfold deficit
  rw [sub_sub_sub_cancel_left,abs_of_nonneg hs.1]
  exact hs.2

theorem change_law {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (hw : w ≤ m)
    (hround : |(w:ℝ)-m*t| ≤ 1) (S : System p (n*m) d) (ρ : DensityMatrix d) :
    |(∑ b : Fin n → Mask m, (∏ i, law w (b i)) *
      deficit S ρ ((reshape Bool n m).symm b)) -
      MaskDerivative.mean (deficit S ρ) t| ≤ n * (Real.sqrt (m/4+1) * Real.log p) := by
  have he : MaskDerivative.mean (deficit S ρ) t =
      ∑ b : Fin n → Mask m, (∏ i, Tilt.maskMass t (b i)) *
        deficit S ρ ((reshape Bool n m).symm b) := by
    change (∑ b, Tilt.maskMass t b * deficit S ρ b) = _
    rw [← (reshape Bool n m).symm.sum_comp (fun b => Tilt.maskMass t b * deficit S ρ b)]
    refine sum_congr rfl fun b _ => ?_
    rw [ChartPresentation.weight,Equiv.apply_symm_apply]
    rfl
  rw [he]
  exact couple_words ht (Real.log_natCast_nonneg _) hw hround _ (words (nested S ρ))

end EntanglementCost.Masks
end
end

/- EntanglementCost.Reported -/
section
/-! A randomly chosen public flag followed by uniform private randomness. -/
noncomputable section
namespace EntanglementCost.Reported
open Nonadditivity Channels Entropy StateEnsembles
open scoped Matrix
variable {F G d : Type} [Fintype F] [DecidableEq F] [Fintype G] [DecidableEq G]
  [Nonempty G] [Fintype d] [DecidableEq d]

def mass (q : F → ℝ) (a : F × G) := q a.1 * (1 / (Fintype.card G:ℝ))

omit [Fintype F] [DecidableEq F] [DecidableEq G] in
theorem mass_nonneg (q : F → ℝ) (hq : ∀ x, 0 ≤ q x) (a : F × G) :
    0 ≤ mass q a := mul_nonneg (hq _) (by positivity)

omit [DecidableEq F] [DecidableEq G] in
theorem mass_total (q : F → ℝ) (hs : ∑ x, q x = 1) :
    ∑ a : F × G, mass q a = 1 := by
  rw [Fintype.sum_prod_type]
  have h (x : F) : ∑ y : G, mass q (x,y) = q x := by
    simp only [mass,← Finset.mul_sum]
    simp [Fintype.card_ne_zero]
  simp only [h,hs]

variable (q : F → ℝ) (hq : ∀ x, 0 ≤ q x) (hs : ∑ x, q x = 1)
  (U : F → G → unitary (Matrix d d ℂ))

def channel : KrausChannel d (F × d) (F × G) :=
  Flagged.channel (mass q) (mass_nonneg q hq) (mass_total q hs)
    (fun a => U a.1 a.2) Prod.fst

omit [DecidableEq G] in
theorem block (X : Matrix d d ℂ) (b : F) (i j : d) :
    ((channel q hq hs U).map X) (b,i) (b,j) =
      (q b : ℂ) * ((KrausChannel.uniformUnitary (U b)).map X) i j := by
  rw [channel, Flagged.channel_entry,if_pos rfl,Fintype.sum_prod_type,Finset.sum_eq_single b]
  · simp only [if_true,KrausChannel.uniformUnitary,KrausChannel.randomUnitary_map,
      Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,Finset.mul_sum,mass,
      Complex.ofReal_mul,mul_assoc]
  · intro x _ h
    simp [h]
  · simp

omit [DecidableEq G] in
theorem entropy (ρ : DensityMatrix d) :
    ((channel q hq hs U).output ρ).vonNeumann = shannon q +
      ∑ b, q b * ((KrausChannel.uniformUnitary (U b)).output ρ).vonNeumann := by
  apply FlagEntropy.entropy_of_flags q hq hs _
  · exact fun b => block q hq hs U ρ.matrix b
  · intro b c h i j
    simp only [KrausChannel.output_matrix,channel,Flagged.channel_entry,if_neg h]

variable [Nonempty d]

theorem mixed :
    ((channel q hq hs U).output (maximallyMixed d)).vonNeumann =
      shannon q + Real.log (Fintype.card d) := by
  have he (b : F) : ((KrausChannel.uniformUnitary (U b)).output (maximallyMixed d)).vonNeumann =
      Real.log (Fintype.card d) := by
    refine le_antisymm (DensityMatrix.vonNeumann_le_log_dim _) ?_
    have h := (MaskLipschitz.uniform_cost (U b) (maximallyMixed d)).1
    rwa [maximallyMixed_entropy] at h
  simp only [entropy,he,← Finset.sum_mul,hs,one_mul]

omit [DecidableEq G] in
theorem holevo (R : ℝ) (h : ∀ ρ : DensityMatrix d,
    (∑ b, q b * (Real.log (Fintype.card d) -
      ((KrausChannel.uniformUnitary (U b)).output ρ).vonNeumann)) ≤ R) :
    (channel q hq hs U).holevo ≤ R := by
  let u := shannon q + Real.log (Fintype.card d)
  have k (a : ℝ) : ∑ b, q b * a = a := by rw [← Finset.sum_mul,hs,one_mul]
  have hh := FlagEntropy.range_holevo (channel q hq hs U) (u-R) u (fun ρ => by
    rw [entropy]
    have lo := h ρ
    simp only [mul_sub, Finset.sum_sub_distrib,k] at lo
    have up := Finset.sum_le_sum (s := Finset.univ) (fun b _ => mul_le_mul_of_nonneg_left
      (((KrausChannel.uniformUnitary (U b)).output ρ).vonNeumann_le_log_dim) (hq b))
    rw [k] at up
    dsimp [u]; constructor <;> linarith only [lo,up])
  linarith only [hh]

end EntanglementCost.Reported
end
end

/- EntanglementCost.ReportPower -/
section
/-! Report strings and hidden samples for tensor powers of a public-flag channel. -/
noncomputable section
namespace EntanglementCost.Reported
open Nonadditivity Entropy Channels RegularizedHolevo
open scoped Matrix
variable {F G d Z : Type} [Fintype F] [DecidableEq F] [Nonempty F] [Fintype G]
  [DecidableEq G] [Nonempty G] [Fintype d] [DecidableEq d] [Nonempty d]
  [Fintype Z] [DecidableEq Z] [Nonempty Z]

omit [DecidableEq G] [DecidableEq Z] in
theorem power (q : F → ℝ) (hq : ∀ x, 0 ≤ q x) (hs : ∑ x, q x = 1)
    (U : F → G → unitary (Matrix d d ℂ)) (n : ℕ)
    (e : Z ≃ (Fin (n+1) → G))
    (A : (Fin (n+1) → F) → Z → unitary (Matrix (Fin (n+1) → d) (Fin (n+1) → d) ℂ))
    (ha : ∀ b z (x y : Fin (n+1) → d), (A b z : Matrix _ _ ℂ) x y =
      ∏ j, (U (b j) (e z j) : Matrix d d ℂ) (x j) (y j)) :
    (positiveTensorPower (channel q hq hs U) n).holevo =
      (channel (fun b => ∏ i, q (b i)) (fun b => Finset.prod_nonneg fun _ _ => hq _)
        (by rw [← Fintype.prod_sum]; simp [hs]) A).holevo := by
  let E := (Equiv.arrowProdEquivProdArrow (Fin (n+1)) (fun _ => F) (fun _ => G)).trans
    ((Equiv.refl _).prodCongr e.symm)
  let X (k : F × G) := U k.1 k.2
  let V (a : Fin (n+1) → F × G) := A (E a).1 (E a).2
  have ten (k : Fin (n+1) → F × G) (x y : Fin (n+1) → d) :
      (V k : Matrix _ _ ℂ) x y = ∏ j, (X (k j) : Matrix d d ℂ) (x j) (y j) := by
    unfold V
    rw [ha]
    change (∏ j, (U (k j).1 (e (e.symm (Prod.snd ∘ k)) j) : Matrix d d ℂ) (x j) (y j)) = _
    rw [Equiv.apply_symm_apply]
    rfl
  unfold channel
  rw [TensorFlags.power_holevo _ _ _ X Prod.fst n V ten]
  apply KrausChannel.holevo_eq_of_map_eq
  intro B
  symm
  refine KrausChannel.map_eq_of_kraus_equiv _ _ E ?_ B
  rintro ⟨b,z⟩
  ext ⟨c,x⟩ y : 1
  rw [Flagged.independentChannel,TensorFlags.flagged_kraus,TensorFlags.flagged_kraus]
  have eq : Prod.fst ∘ E.symm (b,z) = b := rfl
  have hv : V (E.symm (b,z)) = A b z := by simp [V]
  have mw : (∏ i, mass q ((E.symm (b,z)) i)) =
      mass (fun b : Fin (n+1) → F => ∏ i, q (b i)) (b,z) := by
    have hz : Fintype.card Z = Fintype.card G ^ (n+1) := by
      rw [Fintype.card_congr e,Fintype.card_fun,Fintype.card_fin]
    change (∏ i, q (b i) * (1/(Fintype.card G:ℝ))) = (∏ i, q (b i)) * (1/(Fintype.card Z:ℝ))
    simp [Finset.prod_mul_distrib,hz]
  simp only [Function.id_comp,eq,hv,mw]

end EntanglementCost.Reported
end
end

/- EntanglementCost.FixedChannel -/
section
/-! The first channel of Theorem 2. Alice receives the protected set.
Bob's environment retains the full sample, including a copy of the set. -/
noncomputable section
namespace EntanglementCost.Masks
open Nonadditivity Channels Entropy RegularizedHolevo ChartPresentation
open PhysicalSprinkling DeterministicCatalogue
open scoped Matrix
variable {m w p : ℕ} [Fact p.Prime] {d : Type} [Fintype d] [DecidableEq d]

def fixed (hw : w ≤ m) (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ)) :=
  Reported.channel (law w) (nonneg w) (total hw)
    (fun b y => U (MaskAction.erase b y))

variable [Nonempty d]

theorem fixed_mixed (hw : w ≤ m) (U : (Fin m → ZMod p) → unitary (Matrix d d ℂ)) :
    ((fixed hw U).output (maximallyMixed d)).vonNeumann =
      shannon (law (m:=m) w) + Real.log (Fintype.card d) :=
  Reported.mixed _ _ _ _

theorem fixed_power (hw : w ≤ m) (S : System p m d) (n : ℕ) (R : ℝ)
    (h : ∀ ρ : DensityMatrix (Fin (n+1) → d),
      (∑ b : Fin (n+1) → Mask m, (∏ i, law w (b i)) *
        deficit (productSystem (fun _ : Fin (n+1) => S)) ρ ((reshape Bool (n+1) m).symm b)) ≤ R) :
    (positiveTensorPower (fixed hw S.U) n).holevo ≤ R := by
  let E := reshape (ZMod p) (n+1) m
  let T := productSystem (fun _ : Fin (n+1) => S)
  let A (b : Fin (n+1) → Mask m) (z : Fin ((n+1)*m) → ZMod p) :=
    T.U (MaskAction.erase ((reshape Bool (n+1) m).symm b) z)
  have ha (b : Fin (n+1) → Mask m) (z : Fin ((n+1)*m) → ZMod p) (x y : Fin (n+1) → d) :
      (A b z : Matrix _ _ ℂ) x y =
        ∏ j, (S.U (MaskAction.erase (b j) (E z j)) : Matrix d d ℂ) (x j) (y j) := by
    change (∏ j, (S.U (BlockCoordinates.blocks (n+1) m
      (MaskAction.erase ((reshape Bool (n+1) m).symm b) z) j) : Matrix d d ℂ) (x j) (y j)) = _
    refine Finset.prod_congr rfl fun j _ => ?_
    have he : BlockCoordinates.blocks (n+1) m
        (MaskAction.erase ((reshape Bool (n+1) m).symm b) z) j =
        MaskAction.erase (b j) (E z j) := by
      funext i
      change (if (reshape Bool (n+1) m ((reshape Bool (n+1) m).symm b)) j i
        then 0 else E z j i) = _
      rw [Equiv.apply_symm_apply]
      rfl
    rw [he]
  unfold fixed
  rw [Reported.power _ _ _ _ n E A ha]
  exact Reported.holevo _ _ _ _ _ h

theorem fixed_rate {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (hw : w ≤ m)
    (hround : |(w:ℝ)-m*t| ≤ 1) (S : System p m d) (n : ℕ) (R : ℝ)
    (h : ∀ ρ : DensityMatrix (Fin (n+1) → d),
      MaskDerivative.mean (deficit (productSystem (fun _ : Fin (n+1) => S)) ρ) t ≤ R) :
    (positiveTensorPower (fixed hw S.U) n).holevo ≤
      R + ((n+1:ℕ):ℝ) * (Real.sqrt (m/4+1) * Real.log p) := by
  apply fixed_power
  intro ρ
  have est := (abs_le.mp (change_law ht hw hround
    (productSystem (fun _ : Fin (n+1) => S)) ρ)).2
  linarith only [h ρ, est]

end EntanglementCost.Masks
end
end

/- CapacityGap.BellTensor -/
section
noncomputable section
namespace Nonadditivity.BellTensor
open Finset Channels
open scoped Classical Matrix Kronecker

variable {d e F S K H : Type*} [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e]
    [Fintype F] [DecidableEq F] [Fintype S] [DecidableEq S] [Fintype K] [Fintype H]

theorem joint_map (w : K → ℝ) (hw : ∀ k,0≤w k) (nw : ∑ k,w k=1)
    (v : H → ℝ) (hv : ∀ k,0≤v k) (nv : ∑ k,v k=1) (U : K → unitary (Matrix d d ℂ)) (V : H → unitary (Matrix e e ℂ))
    (f : K → F) (s : H → S) (X : Matrix (d×e) (d×e) ℂ) :
    let C := ((Flagged.channel w hw nw U f).tensor (Flagged.channel v hv nv V s)).reindex
      (Equiv.refl _) (Equiv.prodProdProdComm F d S e)
    let A := Flagged.channel (fun x : K×H => w x.1*v x.2) (fun x => mul_nonneg (hw _) (hv _))
      (by simp [Fintype.sum_prod_type,←Finset.mul_sum,nw,nv])
      (fun x => tensorUnitary (U x.1) (V x.2)) (fun x => (f x.1,s x.2))
    C.map X=A.map X := by
  intro C A
  apply (KrausChannel.map_eq_of_kraus_equiv C A (Equiv.refl _) _ X).symm
  intro x
  ext ⟨⟨a,b⟩,⟨i,j⟩⟩ ⟨k,l⟩ : 1
  change (Flagged.channel _ _ _ _ _).kraus x ((a,b),(i,j)) (k,l) =
      (Flagged.channel w hw nw U f).kraus x.1 (a,i) k * (Flagged.channel v hv nv V s).kraus x.2 (b,j) l
  rw [TensorFlags.flagged_kraus,TensorFlags.flagged_kraus,TensorFlags.flagged_kraus]
  simp only [Prod.mk.injEq,tensorUnitary,Matrix.kronecker_apply,Real.sqrt_mul (hw _),Complex.ofReal_mul]
  by_cases h1 : f x.1=a <;> by_cases h2 : s x.2=b <;> simp [h1,h2]
  ring

end Nonadditivity.BellTensor
end
end
/- Nonadditivity.BellOutput -/
section
/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/


/-!
# Concrete normalized Bell states and conjugate-unitary invariance

The Bell vectors and density matrices below are actual finite complex
vectors and positive trace-one matrices. No Bell entropy estimate is
postulated.
-/

noncomputable section

namespace Nonadditivity.BellOutput

open Nonadditivity.Entropy
open scoped BigOperators ComplexOrder ComplexConjugate Kronecker Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
theorem star_mulVec {κ : Type*} [Fintype κ] (A : Matrix ι κ ℂ) (v : κ → ℂ) :
    star (A *ᵥ v) = star v ᵥ* A.conjTranspose := by
  ext i
  simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply,
    mul_comm]

omit [Fintype ι] [DecidableEq ι] [Nonempty ι] in
/-- Conjugation transports the rank-one matrix of a vector. -/
theorem conjugation_vecMulVec {κ : Type*} [Fintype κ]
    (A : Matrix ι κ ℂ) (v : κ → ℂ) :
    A * Matrix.vecMulVec v (star v) * A.conjTranspose =
      Matrix.vecMulVec (A *ᵥ v) (star (A *ᵥ v)) := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, star_mulVec]

end Nonadditivity.BellOutput
end
end

/- CapacityGap.BellReadout -/
section
noncomputable section

open scoped Matrix BigOperators Kronecker

namespace Nonadditivity.BellReadout

open Entropy Channels StateEnsembles
/-- A classical mixture of projectors onto the columns of a unitary is
diagonal in that unitary basis, with the mixing law as its eigenvalues. -/
theorem projector_mixture {I : Type*} [Fintype I] [DecidableEq I]
    (U : unitary (Matrix I I ℂ)) (p : I → ℝ) :
    (∑ a, (p a : ℂ) • Matrix.vecMulVec (fun i => (U : Matrix I I ℂ) i a)
      (star (fun i => (U : Matrix I I ℂ) i a))) =
    (U : Matrix I I ℂ) * Matrix.diagonal (fun a => (p a : ℂ)) * (star U : Matrix I I ℂ) := by
  ext i j : 1
  rw [Matrix.mul_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec,
    Pi.star_apply, Matrix.of_apply, Matrix.mul_diagonal, Matrix.star_apply]
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Projective phases disappear in the Bell density matrix, leaving the
translated Bell label as the entire output of the two displacement branches. -/
theorem displaced_bell_projector {d G : Type*} [Fintype d] [AddCommGroup G]
    (W : G → Matrix d d ℂ) (phase : G → G → ℂ)
    (hadd : ∀ u v, W u * W v = phase u v • W (u + v))
    (hadj : ∀ u, (W u)ᴴ = W (-u)) (hphase : ∀ u v, Complex.normSq (phase u v) = 1)
    (a y z : G) (c : ℂ) :
    let A := (W y) ⊗ₖ ((W z).map (starRingEnd ℂ))
    let ψ := fun b => c • Flagged.bellAmplitude (W b)
    A * Matrix.vecMulVec (ψ a) (star (ψ a)) * Aᴴ =
      Matrix.vecMulVec (ψ (a+y-z)) (star (ψ (a+y-z))) := by
  dsimp only
  rw [BellOutput.conjugation_vecMulVec, Matrix.mulVec_smul,
    Flagged.weyl_bell_displacement W phase hadd hadj]
  let t := phase y a * phase (y+a) (-z)
  have ht : t * star t = 1 := by
    change t * (starRingEnd ℂ) t = 1
    rw [Complex.mul_conj]
    simp [t, Complex.normSq_mul, hphase]
  ext i j : 1
  change (c * (t * _)) * star (c * (t * _)) = (c * _) * star (c * _)
  simp only [star_mul]
  linear_combination (c * Flagged.bellAmplitude (W (a+y-z)) i *
    star (Flagged.bellAmplitude (W (a+y-z)) j) * star c) * ht


variable {m p h : ℕ} [NeZero p]

/-- The product list of possible difference displacements at the reported flag.
Retained sites use the reported list, and the remaining coordinates are uniform. -/
def noiseSupport (H : Fin m → Finset (ZMod p)) (b : Fin m → Bool) : Finset (Fin m → ZMod p) :=
  Fintype.piFinset (fun i => if b i then H i else Finset.univ)
end Nonadditivity.BellReadout
end
end
/- CapacityGap.BellDraw -/
section
/-! The physical draws themselves induce the uniform difference law in the Bell readout. -/
noncomputable section
namespace Nonadditivity.BellDraw
open Finset
open scoped Classical
variable {p h m : ℕ} [NeZero p]

private theorem site (hh : 0<h) (b : Bool) (H : Finset (ZMod p)) (e : Fin h ≃ ↥H) (v : ZMod p) :
    (∑ k : ZMod p × Fin h, if (if b then 0 else k.1)-(e k.2).val=v then (p:ℝ)⁻¹*(h:ℝ)⁻¹ else 0) =
      Bell.uniformOn (if b then H.map (Equiv.neg (ZMod p)).toEmbedding else univ) v := by
  have hp : (p:ℝ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  have h' : (h:ℝ)≠0 := Nat.cast_ne_zero.mpr hh.ne'
  have hc : H.card=h := by simpa using (Fintype.card_congr e).symm
  rw [Fintype.sum_prod_type]
  cases b with
  | false =>
    rw [sum_comm]
    simp [sub_eq_iff_eq_add,Bell.uniformOn,ZMod.card,h',mul_left_comm]
  | true =>
    simp only [if_true,zero_sub,neg_eq_iff_eq_neg]
    rw [e.sum_comp (fun y : ↥H => if y.val = -v then (p:ℝ)⁻¹*(h:ℝ)⁻¹ else 0)]
    have mem : v ∈ H.map (Equiv.neg _).toEmbedding ↔ -v∈H := by simp
    rw [Finset.sum_coe_sort H (fun u => if u = -v then (p:ℝ)⁻¹*(h:ℝ)⁻¹ else 0)]
    simp only [sum_ite_eq',sum_const,card_univ,ZMod.card,nsmul_eq_mul,Bell.uniformOn,card_map,hc,mem]
    by_cases z : -v∈H <;> simp [z,hp]

def draw {H : Fin m → Finset (ZMod p)} (e : ∀ i, Fin h ≃ ↥(H i)) (r : Fin m → Fin h) : Fin m → ZMod p := fun i => (e i (r i)).val

theorem law (hh : 0<h) (b : Fin m → Bool) (H : Fin m → Finset (ZMod p)) (e : ∀ i,Fin h ≃ ↥(H i))
    (v : Fin m → ZMod p) :
    (∑ y : Fin m → ZMod p, ∑ r : Fin m → Fin h,
      if MaskAction.erase b y-draw e r=v then ((p:ℝ)^m)⁻¹*((h:ℝ)^m)⁻¹ else 0) =
      Bell.uniformOn (BellReadout.noiseSupport (fun i => (H i).map (Equiv.neg _).toEmbedding) b) v := by
  let T (i : Fin m) (k : ZMod p×Fin h) := if (if b i then 0 else k.1)-(e i k.2).val=v i then (p:ℝ)⁻¹*(h:ℝ)⁻¹ else 0
  let E := Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => ZMod p) (fun _ => Fin h)
  rw [←Fintype.sum_prod_type' (fun y r => if MaskAction.erase b y-draw e r=v then ((p:ℝ)^m)⁻¹*((h:ℝ)^m)⁻¹ else 0)]
  rw [←E.sum_comp]
  have point (k : Fin m → ZMod p×Fin h) :
      (if MaskAction.erase b (E k).1-draw e (E k).2=v then ((p:ℝ)^m)⁻¹*((h:ℝ)^m)⁻¹ else 0)=∏ i,T i (k i) := by
    simp only [T,Fintype.prod_ite_zero,funext_iff,Pi.sub_apply,MaskAction.erase,draw,E,
      Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_pow,inv_pow]
    rfl
  simp_rw [point]
  rw [←Fintype.prod_sum]
  have hs (i) : (∑ k,T i k)=Bell.uniformOn (if b i then (H i).map (Equiv.neg _).toEmbedding else univ) (v i) :=
    site hh (b i) (H i) (e i) (v i)
  simp_rw [hs]
  simp only [Bell.uniformOn,BellReadout.noiseSupport,Fintype.prod_ite_zero,Fintype.mem_piFinset,
    Fintype.card_piFinset,Nat.cast_prod,Finset.prod_inv_distrib]

theorem expectation (hh : 0<h) (b : Fin m → Bool) (H : Fin m → Finset (ZMod p)) (e : ∀ i,Fin h ≃ ↥(H i))
    (a : Fin m → ZMod p) (f : (Fin m → ZMod p) → ℂ) :
    (∑ y : Fin m → ZMod p, ∑ r : Fin m → Fin h, (((p:ℝ)^m)⁻¹*((h:ℝ)^m)⁻¹:ℝ) *
      f (a+MaskAction.erase b y-draw e r)) =
    ∑ w, (Bell.uniformOn (BellReadout.noiseSupport (fun i => (H i).map (Equiv.neg _).toEmbedding) b) (w-a):ℂ)*f w := by
  let c : ℝ := ((p:ℝ)^m)⁻¹*((h:ℝ)^m)⁻¹
  let z (y r) := MaskAction.erase b y-draw e r
  let F (u : Fin m → ZMod p) := f (a+u)
  have tie (y r) : a+MaskAction.erase b y-draw e r=a+z y r := by dsimp [z]; abel
  simp_rw [tie]
  change (∑ y,∑ r,(c:ℂ)*F (z y r))=_
  rw [←Equiv.sum_comp (Equiv.addLeft a) (fun w => (Bell.uniformOn (BellReadout.noiseSupport (fun i => (H i).map (Equiv.neg _).toEmbedding) b) (w-a):ℂ)*f w)]
  simp only [Equiv.coe_addLeft,add_sub_cancel_left]
  simp_rw [←law hh b H e]
  push_cast
  simp only [Finset.sum_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro y _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro r _
  simp [F,z,c,apply_ite,ite_mul]

end Nonadditivity.BellDraw
end
end
/- CapacityGap.DilationBell -/
section
noncomputable section
namespace Nonadditivity.Dilation

open Finset Channels BellColumns BellTensor
open SubsetCapacity (prob prob_sum pairChannel)
open scoped Classical Matrix Kronecker ComplexOrder

variable {p m h : ℕ} [Fact p.Prime] {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]

local notation "G" => Fin m → ZMod p
local notation "M" => Fin m → Bool
local notation "F" => Fin m → (ZMod p)ˣ
local notation "R" => Fin m → Fin h
/-- On a retained coordinate the possible Bell errors are the negated
multiples of the reported multiplier. -/
def bellErrors (hhp : h ≤ p) (A : F) (i : Fin m) : Finset (ZMod p) :=
  (symbols hhp (A i)).map (Equiv.neg (ZMod p)).toEmbedding

end Nonadditivity.Dilation
end
end

/- CapacityGap.BellDecode -/
section
/-! Diagonalization of every physical flagged Bell output in one fixed unitary basis. -/
noncomputable section
namespace Nonadditivity.BellDecode
open Finset Entropy Channels BellColumns
open scoped Classical Matrix Kronecker
variable {d G F : Type*} [Fintype d] [Nonempty d] [Fintype G] [DecidableEq G]
  [Fintype F] [DecidableEq F] (W : G → Matrix d d ℂ)
  (orth : ∀ a b, ((W a)ᴴ*W b).trace=if a=b then (Fintype.card d:ℂ) else 0) (e : (d×d) ≃ G)

def basis := BellTensor.tensorUnitary (1:unitary (Matrix F F ℂ)) (decoder W orth e)

theorem entry (w : F×G → ℝ) (s t : F) (x y : G) :
    ((basis (F:=F) W orth e : Matrix (F×G) (F×G) ℂ)*Matrix.diagonal (fun z => (w z:ℂ))*
      (star (basis (F:=F) W orth e) : Matrix (F×G) (F×G) ℂ)) (s,x) (t,y) =
      if s=t then ∑ u, (w (s,u):ℂ)*projector W u (e.symm x) (e.symm y) else 0 := by
  rw [←BellReadout.projector_mixture]
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Fintype.sum_prod_type,Matrix.vecMulVec,Pi.star_apply,
    basis,BellTensor.tensorUnitary,show ((1:unitary (Matrix F F ℂ)):Matrix F F ℂ)=1 from rfl,Matrix.kronecker_apply,Matrix.one_apply,decoder,Matrix.of_apply]
  by_cases eq : s=t
  · subst t
    rw [if_pos rfl,sum_eq_single s]
    · simp [projector,Matrix.vecMulVec]
    · intro k _ hk; simp [Ne.symm hk]
    · simp
  · rw [if_neg eq]
    apply sum_eq_zero
    intro k _
    by_cases h : s=k
    · subst k; simp [Ne.symm eq]
    · simp [h]

end Nonadditivity.BellDecode
end
end

/- EntanglementCost.FixedBell -/
section
/-!
# Joint output on each Bell input

This is the calculation in CapacityGap.DilationBell with the flag and
the hidden word sampled separately. The support of the resulting
diagonal is what controls the exact preparation cost.
-/
noncomputable section
namespace EntanglementCost.Masks
open Nonadditivity Dilation
open Finset Channels BellColumns BellTensor
open SubsetCapacity (prob prob_sum pairChannel)
open scoped Classical Matrix Kronecker ComplexOrder

variable {p m h w : ℕ} [Fact p.Prime] {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]

local notation "G" => Fin m → ZMod p
local notation "M" => Fin m → Bool
local notation "F" => Fin m → (ZMod p)ˣ
local notation "R" => Fin m → Fin h

private theorem sum_at_flags (b : M) (A : F) (f : M → G → F → R → ℂ) :
    (∑ k : (M × G) × (F × R),
      if (k.1.1, k.2.1) = (b, A) then
        f (k.1.1) (k.1.2) k.2.1 k.2.2 else 0) =
      ∑ y, ∑ r, f b y A r := by
  simp only [Fintype.sum_prod_type]
  change (∑ b', ∑ y, ∑ A', ∑ r, if (b', A') = (b, A) then f b' y A' r else 0) = _
  rw [sum_eq_single b]
  · apply sum_congr rfl
    intro y _
    rw [sum_eq_single A]
    · simp
    · intro A' _ hA; simp [hA]
    · simp
  · intro b' _ hb; simp [hb]
  · simp

private def groupedPair (hw : w ≤ m) (hh : 0 < h)
    (U : G → unitary (Matrix d d ℂ)) :=
  ((fixed hw U).tensor (partner hh U)).reindex
    (Equiv.refl _) (Equiv.prodProdProdComm M d F d)

private def jointDisplacement (U : G → unitary (Matrix d d ℂ)) (b : M) (A : F)
    (y : G) (r : R) : unitary (Matrix (d × d) (d × d) ℂ) :=
  tensorUnitary (U (MaskAction.erase b y)) (BellOutput.conjugateUnitary (U (word A r)))

private theorem grouped_entry (hw : w ≤ m) (hh : 0 < h)
    (U : G → unitary (Matrix d d ℂ)) (X : Matrix (d × d) (d × d) ℂ)
    (b b' : M) (A A' : F) (i j : d × d) :
    ((groupedPair hw hh U).map X) ((b, A), i) ((b', A'), j) =
      if (b, A) = (b', A') then (law w b * prob F A : ℝ) *
        ∑ y : G, ∑ r : R, (((p : ℝ)^m)⁻¹ * ((h : ℝ)^m)⁻¹ : ℝ) *
        (let V : Matrix (d × d) (d × d) ℂ := jointDisplacement U b A y r
         (V * X * Vᴴ) i j) else 0 := by
  letI : Nonempty (Fin h) := Fin.pos_iff_nonempty.mp hh
  unfold groupedPair fixed Reported.channel partner pairChannel
  rw [joint_map, Flagged.channel_entry]
  split_ifs
  · let f (b : M) (y : G) (A : F) (r : R) : ℂ :=
      (Reported.mass (law w) (b,y) * prob (F × R) (A, r) : ℝ) *
        (let V : Matrix (d × d) (d × d) ℂ := jointDisplacement U b A y r
         (V * X * Vᴴ) i j)
    change (∑ k : (M × G) × (F × R),
      if (k.1.1, k.2.1) = (b, A) then
        f (k.1.1) (k.1.2) k.2.1 k.2.2 else 0) = _
    rw [sum_at_flags, Finset.mul_sum]
    apply sum_congr rfl
    intro y _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro r _
    dsimp only [f]
    rw [← mul_assoc]
    congr 1
    push_cast
    simp [Reported.mass, prob, Fintype.card_prod, ZMod.card, div_eq_mul_inv]
    ring
  · rfl

/-- The same physical tensor channel, with its two public flags next to each
other and its two quantum output indices identified with the Bell alphabet. -/
def fixedReadout (hw : w ≤ m) (hh : 0 < h)
    (U : G → unitary (Matrix d d ℂ)) (e : (d × d) ≃ G) :=
  (((fixed hw U).tensor (partner hh U)).reindex
    (Equiv.refl _) (Equiv.prodProdProdComm M d F d)).reindex
      (Equiv.refl _) ((Equiv.refl (M × F)).prodCongr e)

/-- The joint probability of the two flags and a measured Bell label x₂
conditional on the transmitted label a. -/
def fixedLaw (hhp : h ≤ p) (w : ℕ) (a : G) (x : (M × F) × G) : ℝ :=
  law w x.1.1 * prob F x.1.2 *
    Bell.uniformOn (BellReadout.noiseSupport (bellErrors hhp x.1.2) x.1.1) (x.2-a)

/-- All letters of the physical Bell code are diagonal in the same decoder
basis, with eigenvalues given by the flagged additive error law. -/
theorem fixed_bell_output (U : G → unitary (Matrix d d ℂ)) (W : G → Matrix d d ℂ)
    (hW : ∀ y, W y = (U y : Matrix d d ℂ)) (phase : G → G → ℂ)
    (mul : ∀ y z, W y * W z = phase y z • W (y + z))
    (unit : ∀ y z, Complex.normSq (phase y z) = 1) (adj : ∀ y, (W y)ᴴ = W (-y))
    (orth : ∀ a b, ((W a)ᴴ * W b).trace = if a = b then (Fintype.card d : ℂ) else 0)
    (e : (d × d) ≃ G) (hh : 0 < h) (hhp : h ≤ p)
    (hw : w ≤ m) (a : G) :
    let D : unitary (Matrix ((M × F) × G) ((M × F) × G) ℂ) := BellDecode.basis W orth e
    ((fixedReadout hw hh U e).output (input W orth a)).matrix =
      (D : Matrix _ _ ℂ) * Matrix.diagonal (fun x => (fixedLaw hhp w a x : ℂ)) *
        (star D : Matrix _ _ ℂ) := by
  dsimp only
  let S := groupedPair hw hh U
  let f := (Equiv.refl (M × F)).prodCongr e
  let T := S.reindex (Equiv.refl _) f
  change (T.output (input W orth a)).matrix = _
  have reindex : (T.output (input W orth a)).matrix =
      Matrix.reindex f f ((S.output (input W orth a)).matrix) :=
    KrausChannel.reindex_map S (Equiv.refl _) f _
  rw [reindex]
  ext ⟨⟨b, A⟩, x⟩ ⟨⟨b', A'⟩, y⟩ : 1
  rw [BellDecode.entry]
  change ((groupedPair hw hh U).map (projector W a)) ((b,A),e.symm x) ((b',A'),e.symm y) = _
  rw [grouped_entry]
  split_ifs
  · let P (w : G) := projector W w (e.symm x) (e.symm y)
    have shift (z : G) (r : R) :
        let V : Matrix (d × d) (d × d) ℂ := jointDisplacement U b A z r
        V * projector W a * Vᴴ = projector W (a + MaskAction.erase b z - word A r) := by
      have law := BellReadout.displaced_bell_projector W phase mul adj unit a
        (MaskAction.erase b z) (word A r) (Real.sqrt (1 / (Fintype.card d : ℝ)) : ℂ)
      dsimp only at law
      simpa only [projector, amplitude, jointDisplacement, tensorUnitary, BellOutput.conjugateUnitary,
        hW] using law
    simp_rw [shift]
    have hexp := BellDraw.expectation hh b (fun i => symbols hhp (A i))
      (fun i => symbolEquiv hhp (A i)) a P
    change ((law w b * prob F A : ℝ) : ℂ) * (∑ z : G, ∑ r : R,
        (((p : ℝ)^m)⁻¹ * ((h : ℝ)^m)⁻¹ : ℝ) *
          P (a + MaskAction.erase b z - BellDraw.draw (fun i => symbolEquiv hhp (A i)) r)) = _
    rw [hexp, Finset.mul_sum]
    apply sum_congr rfl
    intro w _
    simp only [fixedLaw, Complex.ofReal_mul]
    ring_nf
    rfl
  · rfl

end EntanglementCost.Masks
end
end

/- EntanglementCost.LabelCount -/
section
/-! Count all supported Bell labels, flags included, before taking logarithms. -/
noncomputable section
namespace EntanglementCost.Masks
open Nonadditivity Dilation Finset
open scoped Classical
variable {p m h w : ℕ} [Fact p.Prime]
local notation "G" => Fin m → ZMod p
local notation "M" => Fin m → Bool
local notation "F" => Fin m → (ZMod p)ˣ

def rankBound (p m h w : ℕ) [Fact p.Prime] :=
  (layer m w).card * Fintype.card (Fin m → (ZMod p)ˣ) * (h^w * p^(m-w))

theorem support_card (hhp : h ≤ p) (b : Mask m) (A : F) (hb : (sites b).card = w) :
    (BellReadout.noiseSupport (bellErrors hhp A) b).card = h^w * p^(m-w) := by
  rw [BellReadout.noiseSupport,Fintype.card_piFinset]
  have cnt := card_filter_add_card_filter_not (s:=univ) (p:=fun i => b i = true)
  rw [card_univ,Fintype.card_fin] at cnt
  unfold sites at hb
  have neg : (univ.filter (fun i => ¬ b i = true)).card = m-w := by omega
  have he (i : Fin m) :
      (if b i then bellErrors hhp A i else univ).card = if b i then h else p := by
    split <;> simp [bellErrors]
  simp only [he]
  rw [Finset.prod_ite,prod_const,prod_const,hb,neg]

theorem label_count (hhp : h ≤ p) (w : ℕ) (a : G) :
    Fintype.card {x // (fixedLaw hhp w a x : ℂ) ≠ 0} ≤ rankBound p m h w := by
  let P := fun x => (fixedLaw hhp w a x : ℂ) ≠ 0
  let v := h^w * p^(m-w)
  have per (b : M) (A : F) : (∑ y : G, if P ((b,A),y) then 1 else 0) ≤
      if (sites b).card = w then v else 0 := by
    by_cases hb : (sites b).card = w
    · rw [if_pos hb]
      let S := BellReadout.noiseSupport (bellErrors hhp A) b
      calc
        _ ≤ ∑ y : G, if y-a ∈ S then 1 else 0 := by
          refine sum_le_sum fun y _ => ?_
          by_cases hy : y-a ∈ S
          · rw [if_pos hy]; split <;> simp
          · have hn : ¬ P ((b,A),y) := by
              unfold S at hy
              simp [P,fixedLaw,Bell.uniformOn,hy]
            rw [if_neg hn,if_neg hy]
        _ = ∑ y : G, if y ∈ S then 1 else 0 :=
          Equiv.sum_comp (Equiv.subRight a) (fun y => if y ∈ S then (1:ℕ) else 0)
        _ = v := by
          rw [sum_boole,filter_mem_eq_inter,univ_inter,Nat.cast_id]
          exact support_card hhp b A hb
    · simp [P,fixedLaw,law,hb]
  have e : Fintype.card {x // P x} = ∑ x, if P x then (1:ℕ) else 0 := by
    rw [sum_boole,Nat.cast_id,Fintype.card_subtype]
  change Fintype.card {x // P x} ≤ _
  rw [e,Fintype.sum_prod_type,Fintype.sum_prod_type]
  calc
    _ ≤ ∑ b : M, ∑ _ : F, if (sites b).card = w then v else 0 :=
      sum_le_sum fun b _ => sum_le_sum fun A _ => per b A
    _ = rankBound p m h w := by
      rw [sum_comm]
      simp only [← sum_filter,sum_const,card_univ,smul_eq_mul]
      unfold rankBound layer v
      ac_rfl

end EntanglementCost.Masks
end
end


