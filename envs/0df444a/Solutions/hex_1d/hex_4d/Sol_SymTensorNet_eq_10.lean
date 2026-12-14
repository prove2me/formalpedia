-- Prove2me | solution 1 for SymTensorNet.eq_10
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T16:04:25.850876+00:00
-- url     : https://prove2.me/submissions/427883a9-05cc-4dad-9290-161cd04bfad7

import Mathlib
import Definitions.hex_ae.hex_50.Def_SymTensorNet_FewLegs

universe u v w

open SymTensorNet Matrix
open scoped Kronecker

namespace P2M_1d4df0d0

variable {G : Type u} [Group G]

abbrev Um (C : IrrepCatalogue.{u, v} G) (a : C.Charge) (g : G) :
    Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ :=
  (C.rep a g : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ)

lemma Um_mul_star (C : IrrepCatalogue.{u, v} G) (a : C.Charge) (g : G) :
    Um C a g * (Um C a g)ᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp (C.rep a g).2

lemma star_mul_Um (C : IrrepCatalogue.{u, v} G) (a : C.Charge) (g : G) :
    (Um C a g)ᴴ * Um C a g = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp (C.rep a g).2

lemma eq_zero_of_mulVec {p q : ℕ} (X : Matrix (Fin p) (Fin q) ℂ) (h : ∀ v, X *ᵥ v = 0) :
    X = 0 := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one] using this

lemma schur_ne (C : IrrepCatalogue.{u, v} G) (a b : C.Charge) (hab : a ≠ b)
    (X : Matrix (Fin (C.dim a)) (Fin (C.dim b)) ℂ) (hX : ∀ g, Um C a g * X = X * Um C b g) :
    X = 0 := by
  have hker := (C.irrep b).2 (LinearMap.ker (Matrix.toLin' X)) (by
    intro g v hv
    rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hv ⊢
    rw [Matrix.mulVec_mulVec, ← hX g, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero])
  rcases hker with hker | hker
  · have hran := (C.irrep a).2 (LinearMap.range (Matrix.toLin' X)) (by
      intro g v hv
      obtain ⟨w, rfl⟩ := hv
      refine ⟨Um C b g *ᵥ w, ?_⟩
      simp only [Matrix.toLin'_apply]
      rw [Matrix.mulVec_mulVec, ← hX g, ← Matrix.mulVec_mulVec])
    rcases hran with hran | hran
    · apply eq_zero_of_mulVec
      intro v
      have : Matrix.toLin' X v ∈ LinearMap.range (Matrix.toLin' X) := ⟨v, rfl⟩
      rw [hran, Submodule.mem_bot, Matrix.toLin'_apply] at this
      exact this
    · exfalso
      have hinj : Function.Injective (Matrix.toLin' X) := LinearMap.ker_eq_bot.mp hker
      have hsurj : Function.Surjective (Matrix.toLin' X) := LinearMap.range_eq_top.mp hran
      let e := LinearEquiv.ofBijective (Matrix.toLin' X) ⟨hinj, hsurj⟩
      let Y : Matrix (Fin (C.dim b)) (Fin (C.dim a)) ℂ := LinearMap.toMatrix' e.symm.toLinearMap
      apply C.inequiv a b hab
      refine ⟨X, Y, ?_, ?_, hX⟩
      · apply Matrix.toLin'.injective
        rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix']
        apply LinearMap.ext
        intro w
        show Matrix.toLin' X (e.symm w) = w
        exact e.apply_symm_apply w
      · apply Matrix.toLin'.injective
        rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix']
        apply LinearMap.ext
        intro w
        show e.symm (Matrix.toLin' X w) = w
        exact e.symm_apply_apply w
  · apply eq_zero_of_mulVec
    intro v
    have : v ∈ LinearMap.ker (Matrix.toLin' X) := by rw [hker]; trivial
    rwa [LinearMap.mem_ker, Matrix.toLin'_apply] at this

lemma schur_eq (C : IrrepCatalogue.{u, v} G) (a : C.Charge)
    (X : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ) (hX : ∀ g, Um C a g * X = X * Um C a g) :
    ∃ c : ℂ, X = c • 1 := by
  have hpos := (C.irrep a).1
  have : Nonempty (Fin (C.dim a)) := ⟨⟨0, hpos⟩⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (Matrix.toLin' X)
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  refine ⟨c, ?_⟩
  set Y := X - c • (1 : Matrix (Fin (C.dim a)) (Fin (C.dim a)) ℂ) with hY
  have hYU : ∀ g, Um C a g * Y = Y * Um C a g := by
    intro g
    rw [hY, Matrix.mul_sub, Matrix.sub_mul, hX g, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.one_mul]
  have hker := (C.irrep a).2 (LinearMap.ker (Matrix.toLin' Y)) (by
    intro g w hw
    rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hw ⊢
    rw [Matrix.mulVec_mulVec, ← hYU g, ← Matrix.mulVec_mulVec, hw, Matrix.mulVec_zero])
  rcases hker with hker | hker
  · exfalso
    have hmem : v ∈ LinearMap.ker (Matrix.toLin' Y) := by
      rw [LinearMap.mem_ker, Matrix.toLin'_apply, hY, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec]
      have := hv.apply_eq_smul
      rw [Matrix.toLin'_apply] at this
      rw [this, sub_self]
    rw [hker, Submodule.mem_bot] at hmem
    exact hv.2 hmem
  · have hY0 : Y = 0 := eq_zero_of_mulVec Y (fun w => by
      have : w ∈ LinearMap.ker (Matrix.toLin' Y) := by rw [hker]; trivial
      rwa [LinearMap.mem_ker, Matrix.toLin'_apply] at this)
    rw [hY, sub_eq_zero] at hY0
    exact hY0



lemma schur_cast (C : IrrepCatalogue.{u, v} G) {a c : C.Charge} (h : a = c)
    (X : Matrix (Fin (C.dim a)) (Fin (C.dim c)) ℂ) (hX : ∀ g, Um C a g * X = X * Um C c g) :
    ∃ l : ℂ, ∀ i j, X i j = if (i : ℕ) = (j : ℕ) then l else 0 := by
  subst h
  obtain ⟨l, hl⟩ := schur_eq C a X hX
  refine ⟨l, fun i j => ?_⟩
  rw [hl, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; simp
  · rw [if_neg hij, if_neg (fun h => hij (Fin.ext h)), mul_zero]

lemma sum_fin3 {X : Fin 3 → Type*} [∀ s, Fintype (X s)] (φ : ∀ s, X s → ℂ)
    (T : ((s : Fin 3) → X s) → ℂ) :
    ∑ j, (∏ s, φ s (j s)) * T j = ∑ x0 : X 0, φ 0 x0 * ∑ x1 : X 1, φ 1 x1 *
      ∑ x2 : X 2, φ 2 x2 * T (Fin.cons x0 (Fin.cons x1 (Fin.cons x2 finZeroElim))) := by
  rw [← (Fin.consEquiv X).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x0 _ => ?_
  rw [← (Fin.consEquiv _).sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x1 _ => ?_
  rw [← (Fin.consEquiv _).sum_comp, Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x2 _ => ?_
  rw [Fintype.sum_unique]
  have hd : (default : (i : Fin 0) → X i.succ.succ.succ) = finZeroElim := Subsingleton.elim _ _
  rw [hd, Fin.prod_univ_three]
  simp only [mul_assoc]
  rfl

lemma sum_blockDiagonal' {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ}
    (M : ∀ k, Matrix (Fin (d k)) (Fin (d k)) ℂ) (k : ι) (m : Fin (d k))
    (f : (Σ k, Fin (d k)) → ℂ) :
    ∑ x, blockDiagonal' M ⟨k, m⟩ x * f x = ∑ m', M k m m' * f ⟨k, m'⟩ := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single k]
  · simp only [blockDiagonal'_apply_eq]
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro m' _
    rw [blockDiagonal'_apply_ne _ _ _ (Ne.symm hb), zero_mul]
  · intro h; exact absurd (Finset.mem_univ k) h

section Tensor

variable {C : IrrepCatalogue.{u, v} G} {Deg : Fin 3 → Type w} [∀ s, Fintype (Deg s)]
  [∀ s, DecidableEq (Deg s)] (chg : (s : Fin 3) → Deg s → C.Charge)

def mk3 (α : (s : Fin 3) → Deg s) (m : Fin (C.dim (chg 0 (α 0))))
    (n : Fin (C.dim (chg 1 (α 1)))) (o : Fin (C.dim (chg 2 (α 2)))) :
    (s : Fin 3) → LegIdx C chg s :=
  fun s => ⟨α s, (Fin.cons m (Fin.cons n (Fin.cons o finZeroElim)) :
    (s : Fin 3) → Fin (C.dim (chg s (α s)))) s⟩

lemma mk3_eta (i : (s : Fin 3) → LegIdx C chg s) :
    mk3 chg (fun s => (i s).1) (i 0).2 (i 1).2 (i 2).2 = i := by
  funext s; fin_cases s <;> rfl

lemma cons_eq_mk3 (α : (s : Fin 3) → Deg s) (m : Fin (C.dim (chg 0 (α 0))))
    (n : Fin (C.dim (chg 1 (α 1)))) (o : Fin (C.dim (chg 2 (α 2)))) :
    (Fin.cons ⟨α 0, m⟩ (Fin.cons ⟨α 1, n⟩ (Fin.cons ⟨α 2, o⟩ finZeroElim)) :
      (s : Fin 3) → LegIdx C chg s) = mk3 chg α m n o := by
  funext s; fin_cases s <;> rfl

lemma mk3_zero (α : (s : Fin 3) → Deg s) (m : Fin (C.dim (chg 0 (α 0))))
    (n : Fin (C.dim (chg 1 (α 1)))) (o : Fin (C.dim (chg 2 (α 2)))) :
    mk3 chg α m n o 0 = ⟨α 0, m⟩ := rfl

lemma mk3_one (α : (s : Fin 3) → Deg s) (m : Fin (C.dim (chg 0 (α 0))))
    (n : Fin (C.dim (chg 1 (α 1)))) (o : Fin (C.dim (chg 2 (α 2)))) :
    mk3 chg α m n o 1 = ⟨α 1, n⟩ := rfl

lemma mk3_two (α : (s : Fin 3) → Deg s) (m : Fin (C.dim (chg 0 (α 0))))
    (n : Fin (C.dim (chg 1 (α 1)))) (o : Fin (C.dim (chg 2 (α 2)))) :
    mk3 chg α m n o 2 = ⟨α 2, o⟩ := rfl

def blk (T : ((s : Fin 3) → LegIdx C chg s) → ℂ) (α : (s : Fin 3) → Deg s) :
    Matrix (Fin (C.dim (chg 0 (α 0))) × Fin (C.dim (chg 1 (α 1))))
      (Fin (C.dim (chg 2 (α 2)))) ℂ :=
  fun mn o => T (mk3 chg α mn.1 mn.2 o)

lemma sym_sum (T : ((s : Fin 3) → LegIdx C chg s) → ℂ) (g : G) (α : (s : Fin 3) → Deg s)
    (m : Fin (C.dim (chg 0 (α 0)))) (n : Fin (C.dim (chg 1 (α 1))))
    (o : Fin (C.dim (chg 2 (α 2)))) :
    ∑ j : (s : Fin 3) → LegIdx C chg s,
        (∏ s, legMatrix C dir3 chg s g (mk3 chg α m n o s) (j s)) * T j =
      ((Um C (chg 0 (α 0)) g ⊗ₖ Um C (chg 1 (α 1)) g) * blk chg T α *
        (Um C (chg 2 (α 2)) g)ᴴ) (m, n) o := by
  rw [sum_fin3 (fun s x => legMatrix C dir3 chg s g (mk3 chg α m n o s) x) T]
  simp only [mk3_zero, mk3_one, mk3_two, legMatrix]
  simp only [sum_blockDiagonal']
  have h0 : ∀ a, legRep C (dir3 0) a g = Um C a g := fun a => rfl
  have h1 : ∀ a, legRep C (dir3 1) a g = Um C a g := fun a => rfl
  have h2 : ∀ a, legRep C (dir3 2) a g = (Um C a g).map star := fun a => rfl
  simp only [h0, h1, h2, cons_eq_mk3, Matrix.map_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, blk, Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m' _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n' _ => ?_
  refine Finset.sum_congr rfl fun o' _ => ?_
  ring


lemma isSymmetric_iff (T : ((s : Fin 3) → LegIdx C chg s) → ℂ) :
    IsSymmetric C dir3 chg T ↔ ∀ (g : G) (α : (s : Fin 3) → Deg s),
      (Um C (chg 0 (α 0)) g ⊗ₖ Um C (chg 1 (α 1)) g) * blk chg T α *
        (Um C (chg 2 (α 2)) g)ᴴ = blk chg T α := by
  constructor
  · intro h g α
    ext ⟨m, n⟩ o
    rw [← sym_sum]
    exact h g (mk3 chg α m n o)
  · intro h g i
    obtain ⟨α, m, n, o, rfl⟩ : ∃ α m n o, mk3 chg α m n o = i :=
      ⟨_, _, _, _, mk3_eta chg i⟩
    rw [sym_sum, h g α]
    rfl

end Tensor

section Fusion

variable (F : FusionData.{u, v} G)

lemma kron_unitary (a b : F.Charge) (g : G) :
    (Um F.toIrrepCatalogue a g ⊗ₖ Um F.toIrrepCatalogue b g)ᴴ *
      (Um F.toIrrepCatalogue a g ⊗ₖ Um F.toIrrepCatalogue b g) = 1 := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, star_mul_Um, star_mul_Um, one_kronecker_one]

lemma iso_conj_intertwine {a b : F.Charge} (κ : F.Chan a b) (g : G) :
    (F.iso κ)ᴴ * (Um F.toIrrepCatalogue a g ⊗ₖ Um F.toIrrepCatalogue b g) =
      Um F.toIrrepCatalogue (F.out κ) g * (F.iso κ)ᴴ := by
  set K := Um F.toIrrepCatalogue a g ⊗ₖ Um F.toIrrepCatalogue b g with hK
  have hI : K * F.iso κ = F.iso κ * Um F.toIrrepCatalogue (F.out κ) g := F.iso_intertwine κ g
  have h1 : F.iso κ * (Um F.toIrrepCatalogue (F.out κ) g)ᴴ = Kᴴ * F.iso κ := by
    calc F.iso κ * (Um F.toIrrepCatalogue (F.out κ) g)ᴴ
        = (Kᴴ * K) * F.iso κ * (Um F.toIrrepCatalogue (F.out κ) g)ᴴ := by
          rw [hK, kron_unitary, Matrix.one_mul]
      _ = Kᴴ * (F.iso κ * (Um F.toIrrepCatalogue (F.out κ) g *
            (Um F.toIrrepCatalogue (F.out κ) g)ᴴ)) := by
          rw [Matrix.mul_assoc Kᴴ K, hI]; simp only [Matrix.mul_assoc]
      _ = Kᴴ * F.iso κ := by rw [Um_mul_star, Matrix.mul_one]
  have h2 := congrArg Matrix.conjTranspose h1
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_conjTranspose] at h2
  exact h2.symm

/-- The structural tensor of a channel as a matrix. -/
def Qm {a b c : F.Charge} (κ : Chan10 F a b c) :
    Matrix (Fin (F.dim a) × Fin (F.dim b)) (Fin (F.dim c)) ℂ :=
  fun mn o => Q10 F κ mn.1 mn.2 o

lemma Qm_eq {a b c : F.Charge} (κ : Chan10 F a b c) :
    Qm F κ = (F.iso κ.1).submatrix id (Fin.cast (congrArg F.dim κ.2.symm)) := rfl

lemma iso_cast_intertwine {a b c : F.Charge} (κ0 : F.Chan a b) (h : F.out κ0 = c) (g : G) :
    (Um F.toIrrepCatalogue a g ⊗ₖ Um F.toIrrepCatalogue b g) *
        (F.iso κ0).submatrix id (Fin.cast (congrArg F.dim h.symm)) =
      (F.iso κ0).submatrix id (Fin.cast (congrArg F.dim h.symm)) * Um F.toIrrepCatalogue c g := by
  subst h
  have hc : (Fin.cast (congrArg F.dim (rfl : F.out κ0 = F.out κ0).symm)) = id := by
    funext x; rfl
  rw [hc, Matrix.submatrix_id_id]
  exact F.iso_intertwine κ0 g

lemma Qm_intertwine {a b c : F.Charge} (κ : Chan10 F a b c) (g : G) :
    (Um F.toIrrepCatalogue a g ⊗ₖ Um F.toIrrepCatalogue b g) * Qm F κ =
      Qm F κ * Um F.toIrrepCatalogue c g := by
  rw [Qm_eq]; exact iso_cast_intertwine F κ.1 κ.2 g

lemma Qm_orth {a b c : F.Charge} (κ κ' : Chan10 F a b c) :
    (Qm F κ)ᴴ * Qm F κ' = if κ = κ' then 1 else 0 := by
  have key : ∀ o o', ((Qm F κ)ᴴ * Qm F κ') o o' =
      ((F.iso κ.1)ᴴ * F.iso κ'.1) (Fin.cast (congrArg F.dim κ.2.symm) o)
        (Fin.cast (congrArg F.dim κ'.2.symm) o') := by
    intro o o'
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Qm, Q10]
  ext o o'
  rw [key]
  split_ifs with h
  · subst h
    rw [F.iso_isometry, Matrix.one_apply, Matrix.one_apply]
    simp only [Fin.ext_iff, Fin.val_cast]
  · have h1 : κ.1 ≠ κ'.1 := fun h1 => h (Subtype.ext h1)
    rw [F.iso_orthogonal _ _ h1]
    rfl

end Fusion

section Main

variable (F : FusionData.{u, v} G) {Deg : Fin 3 → Type w} [∀ s, Fintype (Deg s)]
  [∀ s, DecidableEq (Deg s)] (chg : (s : Fin 3) → Deg s → F.Charge)

lemma blk_synth10
    (P : (α : (s : Fin 3) → Deg s) → Chan10 F (chg 0 (α 0)) (chg 1 (α 1)) (chg 2 (α 2)) → ℂ)
    (α : (s : Fin 3) → Deg s) :
    blk chg (synth10 F chg P) α = ∑ κ, P α κ • Qm F κ := by
  ext ⟨m, n⟩ o
  rw [Matrix.sum_apply]
  rfl


lemma Qm_mul_blk_synth
    (P : (α : (s : Fin 3) → Deg s) → Chan10 F (chg 0 (α 0)) (chg 1 (α 1)) (chg 2 (α 2)) → ℂ)
    (α : (s : Fin 3) → Deg s) (κ : Chan10 F (chg 0 (α 0)) (chg 1 (α 1)) (chg 2 (α 2))) :
    (Qm F κ)ᴴ * blk chg (synth10 F chg P) α = P α κ • 1 := by
  rw [blk_synth10, Matrix.mul_sum]
  simp only [Matrix.mul_smul, Qm_orth]
  rw [Finset.sum_eq_single κ]
  · simp
  · intro b _ hb; rw [if_neg (Ne.symm hb), smul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma synth10_injective
    (P1 P2 : (α : (s : Fin 3) → Deg s) → Chan10 F (chg 0 (α 0)) (chg 1 (α 1)) (chg 2 (α 2)) → ℂ)
    (h : synth10 F chg P1 = synth10 F chg P2) : P1 = P2 := by
  funext α κ
  have hpos : 0 < F.dim (chg 2 (α 2)) := (F.irrep _).1
  have h1 := Qm_mul_blk_synth F chg P1 α κ
  have h2 := Qm_mul_blk_synth F chg P2 α κ
  rw [h] at h1
  have := congrFun (congrFun (h1.symm.trans h2) ⟨0, hpos⟩) ⟨0, hpos⟩
  simpa using this

lemma synth10_symmetric
    (P : (α : (s : Fin 3) → Deg s) → Chan10 F (chg 0 (α 0)) (chg 1 (α 1)) (chg 2 (α 2)) → ℂ) :
    IsSymmetric F.toIrrepCatalogue dir3 chg (synth10 F chg P) := by
  rw [isSymmetric_iff]
  intro g α
  rw [blk_synth10, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, Qm_intertwine, Matrix.mul_assoc, Um_mul_star,
    Matrix.mul_one]

end Main

lemma decomp (F : FusionData.{u, v} G) {a b c : F.Charge}
    (B : Matrix (Fin (F.dim a) × Fin (F.dim b)) (Fin (F.dim c)) ℂ)
    (hB : ∀ g, (Um F.toIrrepCatalogue a g ⊗ₖ Um F.toIrrepCatalogue b g) * B *
      (Um F.toIrrepCatalogue c g)ᴴ = B) (o0 : Fin (F.dim c)) :
    B = ∑ κ : Chan10 F a b c,
      ((F.iso κ.1)ᴴ * B) (Fin.cast (congrArg F.dim κ.2.symm) o0) o0 • Qm F κ := by
  have hB' : ∀ g, (Um F.toIrrepCatalogue a g ⊗ₖ Um F.toIrrepCatalogue b g) * B =
      B * Um F.toIrrepCatalogue c g := by
    intro g
    calc (Um F.toIrrepCatalogue a g ⊗ₖ Um F.toIrrepCatalogue b g) * B
        = (Um F.toIrrepCatalogue a g ⊗ₖ Um F.toIrrepCatalogue b g) * B *
            ((Um F.toIrrepCatalogue c g)ᴴ * Um F.toIrrepCatalogue c g) := by
          rw [star_mul_Um, Matrix.mul_one]
      _ = ((Um F.toIrrepCatalogue a g ⊗ₖ Um F.toIrrepCatalogue b g) * B *
            (Um F.toIrrepCatalogue c g)ᴴ) * Um F.toIrrepCatalogue c g := by
          simp only [Matrix.mul_assoc]
      _ = B * Um F.toIrrepCatalogue c g := by rw [hB g]
  set X : (κ : F.Chan a b) → Matrix (Fin (F.dim (F.out κ))) (Fin (F.dim c)) ℂ :=
    fun κ => (F.iso κ)ᴴ * B with hXdef
  have hX : ∀ κ g, Um F.toIrrepCatalogue (F.out κ) g * X κ = X κ * Um F.toIrrepCatalogue c g := by
    intro κ g
    simp only [hXdef]
    rw [← Matrix.mul_assoc, ← iso_conj_intertwine, Matrix.mul_assoc, hB', Matrix.mul_assoc]
  have hcomp : B = ∑ κ : F.Chan a b, F.iso κ * X κ := by
    calc B = (∑ κ : F.Chan a b, F.iso κ * (F.iso κ)ᴴ) * B := by
          rw [F.iso_complete, Matrix.one_mul]
      _ = ∑ κ, F.iso κ * X κ := by
          rw [Matrix.sum_mul]; simp only [hXdef, Matrix.mul_assoc]
  have hzero : ∀ κ : F.Chan a b, F.out κ ≠ c → X κ = 0 := fun κ h =>
    schur_ne F.toIrrepCatalogue (F.out κ) c h (X κ) (hX κ)
  have hdiag : ∀ κ : Chan10 F a b c, ∀ p o, X κ.1 p o =
      if (p : ℕ) = (o : ℕ) then X κ.1 (Fin.cast (congrArg F.dim κ.2.symm) o0) o0 else 0 := by
    intro κ p o
    obtain ⟨l, hl⟩ := schur_cast F.toIrrepCatalogue κ.2 (X κ.1) (hX κ.1)
    rw [hl, hl, if_pos (show ((Fin.cast (congrArg F.dim κ.2.symm) o0 : Fin _) : ℕ) = (o0 : ℕ)
      from rfl)]
  ext ⟨m, n⟩ o
  conv_lhs => rw [hcomp]
  rw [Matrix.sum_apply, Matrix.sum_apply]
  rw [← Fintype.sum_subtype_add_sum_subtype (fun κ : F.Chan a b => F.out κ = c)]
  rw [Finset.sum_eq_zero (s := Finset.univ)
    (f := fun κ : {κ // ¬ F.out κ = c} => (F.iso κ.1 * X κ.1) (m, n) o) ?_, add_zero]
  · refine Finset.sum_congr rfl fun κ _ => ?_
    rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    have hs : ∀ p, F.iso κ.1 (m, n) p * X κ.1 p o = F.iso κ.1 (m, n) p *
        (if (p : ℕ) = (o : ℕ) then X κ.1 (Fin.cast (congrArg F.dim κ.2.symm) o0) o0 else 0) :=
      fun p => congrArg (F.iso κ.1 (m, n) p * ·) (hdiag κ p o)
    rw [Finset.sum_congr rfl (fun p _ => hs p)]
    rw [Finset.sum_eq_single (Fin.cast (congrArg F.dim κ.2.symm) o)]
    · rw [if_pos (show ((Fin.cast (congrArg F.dim κ.2.symm) o : Fin _) : ℕ) = (o : ℕ)
        from rfl)]
      simp only [Qm, Q10, hXdef]; ring
    · intro p _ hp
      rw [if_neg, mul_zero]
      intro h; exact hp (Fin.ext h)
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro κ _; rw [hzero κ.1 κ.2, Matrix.mul_zero]; rfl

end P2M_1d4df0d0

open P2M_1d4df0d0 in
theorem solution {G : Type u} [Group G] (F : FusionData.{u, v} G) {Deg : Fin 3 → Type w} [∀ s, Fintype (Deg s)] [∀ s, DecidableEq (Deg s)] (chg : (s : Fin 3) → Deg s → F.Charge) : (∀ P : (α : (s : Fin 3) → Deg s) → Chan10 F (chg 0 (α 0)) (chg 1 (α 1)) (chg 2 (α 2)) → ℂ, IsSymmetric F.toIrrepCatalogue dir3 chg (synth10 F chg P)) ∧ (∀ T : ((s : Fin 3) → LegIdx F.toIrrepCatalogue chg s) → ℂ, IsSymmetric F.toIrrepCatalogue dir3 chg T → ∃! P : (α : (s : Fin 3) → Deg s) → Chan10 F (chg 0 (α 0)) (chg 1 (α 1)) (chg 2 (α 2)) → ℂ, synth10 F chg P = T) := by
  refine ⟨fun P => synth10_symmetric F chg P, fun T hT => ?_⟩
  rw [isSymmetric_iff] at hT
  let P : (α : (s : Fin 3) → Deg s) → Chan10 F (chg 0 (α 0)) (chg 1 (α 1)) (chg 2 (α 2)) → ℂ :=
    fun α κ => ((F.iso κ.1)ᴴ * blk chg T α)
      (Fin.cast (congrArg F.dim κ.2.symm) ⟨0, (F.irrep _).1⟩) ⟨0, (F.irrep _).1⟩
  have hPT : synth10 F chg P = T := by
    funext i
    obtain ⟨α, m, n, o, rfl⟩ : ∃ α m n o, mk3 chg α m n o = i := ⟨_, _, _, _, mk3_eta chg i⟩
    have h3 : blk chg (synth10 F chg P) α = blk chg T α := by
      rw [blk_synth10]
      exact (decomp F (blk chg T α) (fun g => hT g α) ⟨0, (F.irrep _).1⟩).symm
    exact congrFun (congrFun h3 (m, n)) o
  refine ⟨P, hPT, fun P' hP' => ?_⟩
  exact synth10_injective F chg P' P (hP'.trans hPT.symm)
