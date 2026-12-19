-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Support50.P30.kLocalPauli_formulas
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T19:34:43.345527+00:00
-- url     : https://prove2.me/submissions/8d314893-d382-4f72-beb1-3c5b0b4c020e

import Definitions.hex_08.hex_c3.Def_QAlgorithms_Papers_Independent_Support50_P30
noncomputable section
open QAlgorithms QAlgorithms.Papers.Independent.Support50.P30 Finset Matrix
namespace PauliBasis
variable {n : ℕ}

lemma fiber (T : Finset (Fin n)) (k l : ℕ) (hl : l ≤ k) :
    (((univ : Finset (Fin n)).powersetCard k).filter fun s => (s ∩ T).card = l).card =
    (n-T.card).choose (k-l) * T.card.choose l := by
  let P := ((univ : Finset (Fin n)) \ T).powersetCard (k-l) ×ˢ T.powersetCard l
  have e : P.card = (n-T.card).choose (k-l) * T.card.choose l := by
    simp [P,card_powersetCard,card_sdiff_of_subset (subset_univ T)]
  rw [← e]
  have ab (p : Finset (Fin n) × Finset (Fin n)) (hp : p ∈ P) :
      p.1 ∩ T = ∅ ∧ p.2 ⊆ T ∧ p.1.card = k-l ∧ p.2.card = l := by
    simp only [P,mem_product,mem_powersetCard] at hp
    exact ⟨by ext i; simp;intro h;exact (mem_sdiff.mp (hp.1.1 h)).2,hp.2.1,hp.1.2,hp.2.2⟩
  refine card_bij' (fun s _ => (s \ T,s ∩ T)) (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · intro s hs
    simp only [mem_filter,mem_powersetCard] at hs
    simp only [P,mem_product,mem_powersetCard]
    exact ⟨⟨sdiff_subset_sdiff (subset_univ _) (Subset.refl _),by have := card_inter_add_card_sdiff s T;omega⟩,
      inter_subset_right,hs.2⟩
  · intro p hp
    obtain ⟨a,b,c,d⟩ := ab p hp
    have dj : Disjoint p.1 p.2 := Disjoint.mono_right b (disjoint_iff_inter_eq_empty.mpr a)
    simp [mem_powersetCard,card_union_of_disjoint dj,union_inter_distrib_right,a,
      inter_eq_left.mpr b,c,d,Nat.sub_add_cancel hl]
  · intro s _
    ext i; simp; tauto
  · intro p hp
    obtain ⟨a,b,c,d⟩ := ab p hp
    apply Prod.ext
    · change (p.1 ∪ p.2) \ T = p.1
      ext i
      have h : i ∈ p.1 → i ∉ T := fun h => disjoint_left.mp (disjoint_iff_inter_eq_empty.mpr a) h
      have j : i ∈ p.2 → i ∈ T := fun e => b e
      simp; tauto
    · change (p.1 ∪ p.2) ∩ T = p.2
      simp [union_inter_distrib_right,a,inter_eq_left.mpr b]

lemma signs (T : Finset (Fin n)) (k : ℕ) :
    (∑ s ∈ (univ : Finset (Fin n)).powersetCard k, (-1:ℂ)^(s ∩ T).card) =
      (krawtchouk n k T.card : ℂ) := by
  have a (s : Finset (Fin n)) (hs : s ∈ univ.powersetCard k) :
      (s ∩ T).card ∈ range (k+1) :=
    mem_range.mpr (Nat.lt_succ_of_le ((card_le_card inter_subset_left).trans (mem_powersetCard.mp hs).2.le))
  rw [← sum_fiberwise_of_maps_to a,krawtchouk,Complex.ofReal_sum]
  apply sum_congr rfl
  intro l hl
  rw [sum_congr (g:=fun _ => (-1:ℂ)^l) rfl (fun s h => by rw [(mem_filter.mp h).2]),
      sum_const,nsmul_eq_mul,fiber _ _ _ (Nat.le_of_lt_succ (mem_range.mp hl))]
  push_cast
  rfl

lemma entry (k : ℕ) (x y : Qubits n) :
    collective n pauliZ k x y = if x=y then (krawtchouk n k (hammingWeight y) : ℂ) else 0 := by
  rw [collective,Matrix.sum_apply]
  split
  · subst x
    let T := univ.filter (fun j => y j = true)
    rw [show hammingWeight y = T.card from rfl,← signs]
    apply sum_congr rfl
    intro s hs
    have e : s ∩ T = s.filter (fun j => y j = true) := by ext; simp [T]
    simp only [pauliString,pauliZ,diagonal_apply,ite_true,e]
    rw [← prod_filter]
    simp [← prod_filter]
  · rename_i h
    obtain ⟨j,hj⟩ := Function.ne_iff.mp h
    apply sum_eq_zero
    intro s _
    apply prod_eq_zero (mem_univ j)
    simp [pauliZ,hj]

theorem eigen (k : ℕ) (z : Qubits n) :
    act (collective n pauliZ k) (ket z) = (krawtchouk n k (hammingWeight z) : ℂ) • ket z := by
  ext i
  simp [act,ket,entry]
end PauliBasis

namespace SectorProof
set_option maxHeartbeats 1500000
variable {n : ℕ}

variable (S : SchurFrame n) (m : Sector n)
lemma multpos : 0 < qnnSectorMultiplicity n m := by
  have h := m.isLt
  unfold qnnSectorMultiplicity
  cases he : m.val with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_ne_zero,if_false,Nat.succ_sub_one]
    apply Nat.sub_pos_of_lt
    apply Nat.lt_of_mul_lt_mul_right (a := k+1)
    rw [Nat.choose_succ_right_eq]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (Nat.choose_pos (by omega))
def idx (v : Fin (qnnSectorMultiplicity n m)) (j : Fin (blockDim n m)) :
    QnnSchurIndex n := ⟨m,v,j⟩
lemma rows (v : Fin (qnnSectorMultiplicity n m)) :
    rowMap S m v * (rowMap S m v)ᴴ = 1 := by
  ext i j
  change (S.matrix * S.matrixᴴ) (idx m v i) (idx m v j) = _
  rw [S.rows]
  simp [Matrix.one_apply,idx]
lemma compress (v : Fin (qnnSectorMultiplicity n m)) (A : QnnOperator n)
    (D : (l : Sector n) → Matrix (Fin (blockDim n l)) (Fin (blockDim n l)) ℂ)
    (h : S.matrix * A * S.matrixᴴ = qnnSchurBlockDiagonal D) :
    rowMap S m v * A = D m * rowMap S m v := by
  have he : S.matrix * A = qnnSchurBlockDiagonal D * S.matrix := by
    rw [← h,Matrix.mul_assoc _ S.matrixᴴ,S.columns,Matrix.mul_one]
  ext i x
  change (S.matrix * A) (idx m v i) x = _
  rw [he, Matrix.mul_apply, Fintype.sum_sigma]
  rw [Finset.sum_eq_single m]
  · rw [Fintype.sum_prod_type,Finset.sum_eq_single v]
    · simp [qnnSchurBlockDiagonal,idx,Matrix.mul_apply,rowMap]
    · intro w _ hw
      have g : v.val ≠ w.val := fun e => hw (Fin.ext e.symm)
      simp [qnnSchurBlockDiagonal,idx,g]
    · simp
  · intro w _ hw
    simp [qnnSchurBlockDiagonal,idx,Ne.symm hw]
  · simp
lemma intertwine (v : Fin (qnnSectorMultiplicity n m)) (A : QnnOperator n)
    (ha : PermutationEquivariant A) :
    rowMap S m v * A = commonBlock S m A * rowMap S m v := by
  obtain ⟨D,hd⟩ := S.commutant A ha
  have e (w : Fin (qnnSectorMultiplicity n m)) : schurCompression S m w A = D m := by
    rw [schurCompression,compress S m w A D hd,Matrix.mul_assoc,rows,Matrix.mul_one]
  have c : commonBlock S m A = D m := by
    have hp := multpos m
    simp only [commonBlock,aggregate,e,sum_const,card_univ,Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℂ,smul_smul,one_div,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp.ne'),one_smul]
  rw [c,compress S m v A D hd]
def v0 := (⟨0,multpos m⟩ : Fin (qnnSectorMultiplicity n m))
def cut (A : QnnOperator n) := rowMap S m (v0 m) * A * (rowMap S m (v0 m))ᴴ
lemma cutEq (A : QnnOperator n) (ha : PermutationEquivariant A) :
    cut S m A = commonBlock S m A := by
  rw [cut,intertwine S m _ A ha,Matrix.mul_assoc,rows,Matrix.mul_one]
lemma cutMul (A B : QnnOperator n) (ha : PermutationEquivariant A) :
    cut S m (A*B) = cut S m A * cut S m B := by
  rw [cutEq S m A ha,cut,cut,← Matrix.mul_assoc,intertwine S m _ A ha]
  simp only [Matrix.mul_assoc]
def cval := (((n - 2*m.val : ℕ):ℂ) * (((n - 2*m.val : ℕ):ℂ)+2))
lemma spinCut : cut S m (spinCasimir n) = cval m • (1 : Matrix (Fin (blockDim n m)) _ ℂ) := by
  rw [cut,compress S m _ _ _ S.spin,Matrix.mul_assoc,rows,Matrix.mul_one]
  rfl


abbrev BitOp := Matrix Bool Bool ℂ
def ten (a : Fin n → BitOp) : QnnOperator n := Matrix.of fun x y => ∏ j, a j (x j) (y j)
lemma tenmul (a b : Fin n → BitOp) :
    ten a * ten b = ten (fun j => a j * b j) := by
  ext x y
  simp only [ten,Matrix.mul_apply,Matrix.of_apply,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ : Fin n => Bool) (fun j z => a j (x j) z * b j z (y j))).symm
lemma tenone : ten (fun _ : Fin n => 1) = 1 := by
  ext x y
  by_cases h : x=y
  · subst y; simp [ten]
  rw [Matrix.one_apply_ne h]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  exact prod_eq_zero (mem_univ j) (Matrix.one_apply_ne hj)
lemma string (u : BitOp) (s : Finset (Fin n)) :
    pauliString n u s = ten (fun j => if j ∈ s then u else 1) := by
  ext x y
  simp only [pauliString,ten,Matrix.of_apply]
  exact prod_congr rfl fun i _ => by split <;> simp [Matrix.one_apply]
def liftB (n : ℕ) (u : BitOp) := ten (fun _ : Fin n => u)
def site (j : Fin n) (u : BitOp) := ten (fun i => if i=j then u else 1)
lemma expand (u : BitOp) : collective n u 1 = ∑ j : Fin n, site j u := by
  simp [collective,powersetCard_one,sum_map,string,site]
lemma equivariant (M : QnnOperator n)
    (h : ∀ (p : Equiv.Perm (Fin n)) (x y : Qubits n), M (x ∘ p) (y ∘ p) = M x y) :
    PermutationEquivariant M := by
  intro p
  ext x y
  have he (z : Qubits n) : x = (fun j => z (p.symm j)) ↔ x ∘ p = z := by
    constructor
    · rintro rfl; ext j; simp
    · rintro rfl; ext j; simp
  simp only [Matrix.mul_apply,qubitPermutationMatrix,he,ite_mul,mul_ite,mul_one,one_mul,
    zero_mul,mul_zero,sum_ite_eq,sum_ite_eq',mem_univ,ite_true]
  simpa [Function.comp_def] using (h p x (y ∘ p.symm)).symm
lemma eqLift (u : BitOp) : PermutationEquivariant (liftB n u) := by
  apply equivariant
  intro p x y
  exact Equiv.prod_comp p (fun i => u (x i) (y i))
lemma eqCol (u : BitOp) (k : ℕ) : PermutationEquivariant (collective n u k) := by
  apply equivariant
  intro p x y
  simp only [collective,Matrix.sum_apply]
  refine sum_bij' (fun s _ => s.map p.toEmbedding) (fun s _ => s.map p.symm.toEmbedding)
    (by simp [mem_powersetCard]) (by simp [mem_powersetCard]) ?_ ?_ ?_
  · intro s _; ext j; simp
  · intro s _; ext j; simp
  · intro s _
    unfold pauliString
    refine Eq.trans ?_ (Equiv.prod_comp p (fun j => if j ∈ s.map p.toEmbedding then
      u (x j) (y j) else if x j = y j then (1:ℂ) else 0))
    simp [Function.comp_def]
lemma siteMul (j : Fin n) (a b : BitOp) : site j a * site j b = site j (a*b) := by
  rw [site,site,site,tenmul]
  congr 1; funext i; split <;> simp
lemma siteComm (j k : Fin n) (h : j ≠ k) (a b : BitOp) :
    site j a * site k b = site k b * site j a := by
  rw [site,site,tenmul,tenmul]
  congr 1; funext i; by_cases e : i=j
  · subst i; simp [h]
  · simp [e]
lemma siteLin (j : Fin n) (a b : BitOp) (c : ℂ) :
    site j (a+c • b) = site j a + c • site j b := by
  have e (x y : Qubits n) (u : BitOp) : site j u x y =
      u (x j) (y j) * ∏ i ∈ univ.erase j, (1:BitOp) (x i) (y i) := by
    simp only [site,ten,Matrix.of_apply]
    rw [← mul_prod_erase _ _ (mem_univ j),if_pos rfl]
    congr 1
    exact prod_congr rfl fun i hi => by rw [if_neg (mem_erase.mp hi).1]
  ext x y
  simp only [Matrix.add_apply, Matrix.smul_apply,smul_eq_mul,e]
  ring


lemma comm (a b d : BitOp) (c : ℂ) (h : a*b = b*a + c • d) :
    collective n a 1 * collective n b 1 = collective n b 1 * collective n a 1 +
      c • collective n d 1 := by
  simp only [expand]
  rw [Matrix.sum_mul,Matrix.mul_sum _ (fun j => site j a),Finset.smul_sum,← Finset.sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_sum,Matrix.sum_mul]
  have e (k : Fin n) : site j a * site k b = site k b * site j a +
      if j=k then c • site j d else 0 := by
    by_cases he : j=k
    · subst k; rw [siteMul,h,siteLin,siteMul,if_pos rfl]
    · rw [if_neg he,add_zero,siteComm j k he]
  simp only [e,Finset.sum_add_distrib,sum_ite_eq,mem_univ,ite_true]
abbrev X (n : ℕ) := collective n pauliX 1
abbrev Y (n : ℕ) := collective n pauliY 1
abbrev Z (n : ℕ) := collective n pauliZ 1
def E (n : ℕ) := X n + Complex.I • Y n
def F (n : ℕ) := X n + (-Complex.I) • Y n
lemma xy : X n * Y n = Y n * X n + (2*Complex.I) • Z n := by
  apply comm
  ext i j; cases i <;> cases j <;>
    simp [pauliX,pauliY,pauliZ,Matrix.mul_apply,Fintype.sum_bool,diagonal_apply] <;> ring
lemma zx : Z n * X n = X n * Z n + (2*Complex.I) • Y n := by
  apply comm
  ext i j; cases i <;> cases j <;>
    simp [pauliX,pauliY,pauliZ,Matrix.mul_apply,Fintype.sum_bool,diagonal_apply,
      mul_assoc,Complex.I_mul_I] <;> ring
lemma zy : Z n * Y n = Y n * Z n + (-2*Complex.I) • X n := by
  apply comm
  ext i j; cases i <;> cases j <;>
    simp [pauliX,pauliY,pauliZ,Matrix.mul_apply,Fintype.sum_bool,diagonal_apply] <;> ring
lemma ef : E n * F n = spinCasimir n - Z n ^ 2 + (2:ℂ) • Z n := by
  change _ = X n ^ 2 + Y n ^ 2 + Z n ^ 2 - _ + _
  simp only [E,F,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,xy,
    smul_add,smul_smul,neg_mul,mul_neg,mul_left_comm Complex.I (2:ℂ) Complex.I,Complex.I_mul_I,pow_two]
  module
lemma fe : F n * E n = spinCasimir n - Z n ^ 2 + (-2:ℂ) • Z n := by
  change _ = X n ^ 2 + Y n ^ 2 + Z n ^ 2 - _ + _
  simp only [E,F,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,xy,
    smul_add,smul_smul,neg_mul,mul_neg,mul_left_comm Complex.I (2:ℂ) Complex.I,Complex.I_mul_I,pow_two]
  module
lemma zf : Z n * F n = F n * Z n + (-2:ℂ) • F n := by
  simp only [F,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,zx,zy,
    smul_add,smul_smul,neg_mul,mul_neg,mul_left_comm Complex.I (2:ℂ) Complex.I,Complex.I_mul_I]
  module
lemma eqE : PermutationEquivariant (E n) := by
  intro p
  simp only [E,X,Y,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    eqCol (n := n) pauliX 1 p,eqCol (n := n) pauliY 1 p]
lemma eqF : PermutationEquivariant (F n) := by
  intro p
  simp only [F,X,Y,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    eqCol (n := n) pauliX 1 p,eqCol (n := n) pauliY 1 p]


def zval (n t : ℕ) : ℂ := n - 2*(t:ℂ)
def P (n t : ℕ) : QnnOperator n :=
  diagonal (fun x => if hammingWeight x = t then 1 else 0)
lemma wh (x : Qubits n) : hammingWeight x ≤ n :=
  (Finset.card_filter_le _ _).trans (by simp)
lemma ze : Z n = diagonal (fun x => zval n (hammingWeight x)) := by
  ext x y
  have h : krawtchouk n 1 (hammingWeight y) = (n:ℝ) - 2*hammingWeight y := by
    simp [krawtchouk,Finset.sum_range_succ,Nat.cast_sub (wh y)]
    ring
  rw [Z,PauliBasis.entry,h,diagonal_apply]
  split
  · subst x; simp [zval]
  · rfl
lemma eqP (t : ℕ) : PermutationEquivariant (P n t) := by
  apply equivariant
  intro p x y
  have hw : hammingWeight (x ∘ p) = hammingWeight x := by
    unfold hammingWeight
    simp only [Function.comp_apply]
    simpa using Equiv.sum_comp p (fun i => if x i = true then (1:ℕ) else 0)
  have he : x ∘ p = y ∘ p ↔ x = y := ⟨fun h => funext fun i => by
    simpa using congrFun h (p.symm i),by rintro rfl; rfl⟩
  simp only [P,diagonal_apply,hw,he]
lemma zP (t : ℕ) : Z n * P n t = zval n t • P n t := by
  rw [ze]
  ext i j
  rw [diagonal_mul,Matrix.smul_apply,smul_eq_mul]
  by_cases h : hammingWeight i = t
  · rw [h]
  · simp [P,diagonal_apply,h]
lemma fnz (x y : Qubits n) (h : F n x y ≠ 0) :
    hammingWeight x = hammingWeight y + 1 := by
  have he := congrArg (fun A : QnnOperator n => A x y) (zf (n := n))
  simp only [ze,diagonal_mul,mul_diagonal,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,zval] at he
  have ht : (hammingWeight x:ℂ) = hammingWeight y + 1 := by
    apply mul_right_cancel₀ h
    linear_combination -he/2
  exact_mod_cast ht
lemma shift (t : ℕ) : P n (t+1) * F n = F n * P n t := by
  ext i j
  rw [P,P,diagonal_mul,mul_diagonal]
  by_cases h : F n i j = 0
  · simp [h]
  · simp [fnz i j h,mul_comm]
lemma shift0 : P n 0 * F n = 0 := by
  ext i j
  rw [P,diagonal_mul]
  by_cases h : F n i j = 0
  · simp [h]
  · simp [fnz i j h]
lemma endP : P n (n+1) = 0 := by
  ext i j
  simp [P,diagonal_apply, (Nat.ne_of_lt (Nat.lt_succ_of_le (wh i)))]


variable (S : SchurFrame n) (m : Sector n)
def mass (t : ℕ) := (cut S m (P n t)).trace
def b (t : ℕ) := cval m - zval n t ^ 2 + (-2:ℂ)*zval n t
lemma cprod (t : ℕ) (a : ℂ) :
    (cut S m ((spinCasimir n - Z n ^ 2 + a • Z n) * P n t)).trace =
      (cval m - zval n t ^ 2 + a * zval n t) * mass S m t := by
  have e : cut S m (spinCasimir n * P n t) = cval m • cut S m (P n t) := by
    rw [cut,cut,← Matrix.mul_assoc,
      compress S m _ _ _ S.spin,Matrix.smul_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.smul_mul]
    rfl
  rw [Matrix.add_mul,Matrix.sub_mul,Matrix.smul_mul,pow_two,Matrix.mul_assoc (Z n),
    zP,Matrix.mul_smul,zP]
  simp only [cut,Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,
    Matrix.smul_mul] at e ⊢
  rw [e]
  simp only [trace_add,trace_sub,trace_smul,smul_eq_mul,mass,cut]
  ring
lemma link (t : ℕ) :
    b m (t+1) * mass S m (t+1) = b m (t+1) * mass S m t := by
  have he : b m (t+1) = cval m - zval n t ^ 2 + 2*zval n t := by
    simp only [b,zval,Nat.cast_add,Nat.cast_one]; ring
  have h : (cut S m (F n * E n * P n (t+1))).trace = (cut S m (E n * F n * P n t)).trace := by
    rw [Matrix.mul_assoc,cutMul _ _ _ _ eqF,trace_mul_comm,cutMul _ _ _ _ eqE,
      Matrix.mul_assoc,← cutMul _ _ _ _ (eqP _),shift,← cutMul _ _ _ _ eqE,← Matrix.mul_assoc]
  rw [fe,ef,cprod,cprod] at h
  exact h.trans (by rw [he])
lemma before : b m 0 * mass S m 0 = 0 := by
  change (cval m - zval n 0 ^ 2 + (-2:ℂ)*zval n 0) * _ = _
  rw [← cprod,← fe,Matrix.mul_assoc,cutMul _ _ _ _ eqF,trace_mul_comm,
    cutMul _ _ _ _ eqE,Matrix.mul_assoc,← cutMul _ _ _ _ (eqP _),shift0]
  simp [cut]
lemma bnz (t : ℕ) (ha : t ≠ m.val) (hb : t ≠ n-m.val+1) : b m t ≠ 0 := by
  have h := m.isLt
  have e : b m t = 4 * ((t:ℂ) - m.val) * ((n:ℂ) - m.val + 1 - t) := by
    simp only [b,cval,zval,Nat.cast_sub (by omega : 2*m.val ≤ n),Nat.cast_mul,Nat.cast_ofNat]
    ring
  rw [e]
  refine mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr (by exact_mod_cast ha))) (sub_ne_zero.mpr ?_)
  rw [← Nat.cast_sub (by omega : m.val ≤ n)]
  exact_mod_cast Ne.symm hb
lemma jump (t : ℕ) (ha : t+1 ≠ m.val) (hb : t+1 ≠ n-m.val+1) :
    mass S m (t+1) = mass S m t :=
  mul_left_cancel₀ (bnz m _ ha hb) (link S m t)
lemma distribution (t : ℕ) (ht : t ≤ n+1) :
    mass S m t = if m.val ≤ t ∧ t ≤ n-m.val then mass S m m.val else 0 := by
  have hm := m.isLt
  split
  · rename_i h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h.1
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [← Nat.add_assoc,jump S m _ (by omega) (by omega)]
      exact ih (by omega) (by omega)
  · rename_i h
    by_cases hl : t < m.val
    · induction t with
      | zero => exact (mul_eq_zero.mp (before S m)).resolve_left (bnz m _ (by omega) (by omega))
      | succ t ih =>
        rw [jump S m _ (by omega) (by omega)]
        exact ih (by omega) (by omega) (by omega)
    · have htop : mass S m (n+1) = 0 := by simp [mass,endP,cut]
      have aux (j : ℕ) (hj : t ≤ j) (hj' : j ≤ n+1) : mass S m j = mass S m t := by
        induction j, hj using Nat.le_induction with
        | base => rfl
        | succ j hj ih =>
          rw [jump S m _ (by omega) (by omega)]
          exact ih (by omega)
      exact (aux _ ht le_rfl).symm.trans htop


def basis (z : ℂ) : BitOp := Matrix.of fun i j => if i then (if j then -z else z) else 1
def back (z : ℂ) : BitOp := Matrix.of fun i j => if j then (if i then -z/2 else z/2) else 1/2
lemma rotate (chi : BitOp) (hc : chi ∈ ({pauliX, pauliY, pauliZ} : Set _)) :
    ∃ u v : BitOp, v*u = 1 ∧ u*v = 1 ∧ u*pauliZ = chi*u := by
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hc
  rcases hc with rfl|rfl|rfl
  · refine ⟨basis 1,back 1,?_ ,?_,?_⟩ <;> ext i j <;> cases i <;> cases j <;>
      norm_num [basis,back,Matrix.mul_apply,Matrix.one_apply,Fintype.sum_bool,pauliX,pauliZ,diagonal_apply]
  · refine ⟨basis Complex.I,back (-Complex.I),?_ ,?_,?_⟩ <;> ext i j <;> cases i <;> cases j <;>
      norm_num [basis,back,Matrix.mul_apply,Matrix.one_apply,Fintype.sum_bool,pauliY,pauliZ,diagonal_apply,
        div_mul_eq_mul_div,mul_div_assoc',Complex.I_mul_I] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  · exact ⟨1,1,by simp,by simp,by simp⟩
lemma changeBasis (u chi : BitOp) (h : u * pauliZ = chi * u) (k : ℕ) :
    liftB n u * collective n pauliZ k = collective n chi k * liftB n u := by
  rw [collective,collective,Matrix.mul_sum,Matrix.sum_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [liftB,string,string,tenmul,tenmul]
  congr 1; funext j; split <;> simp [h]
variable (S : SchurFrame n) (m : Sector n)
lemma cutOne : cut S m 1 = 1 := by rw [cut,Matrix.mul_one,rows]
lemma shiftAxis (chi : BitOp) (hc : chi ∈ ({pauliX, pauliY, pauliZ} : Set _)) (k : ℕ) (r : ℕ) :
    (commonBlock S m (collective n chi k) ^ r).trace =
    (commonBlock S m (collective n pauliZ k) ^ r).trace := by
  obtain ⟨u,v,hu,hv,h⟩ := rotate chi hc
  have inv (a b : BitOp) (hab : a*b = 1) :
      cut S m (liftB n a) * cut S m (liftB n b) = 1 := by
    rw [← cutMul S m _ _ (eqLift a), liftB,liftB,tenmul]
    simp only [hab,tenone,cutOne]
  have he := congrArg (cut S m) (changeBasis (n := n) u chi h k)
  rw [cutMul _ _ _ _ (eqLift _),cutMul _ _ _ _ (eqCol _ _),
    cutEq _ _ _ (eqCol _ _),cutEq _ _ _ (eqCol _ _)] at he
  have p := (show SemiconjBy (cut S m (liftB n u)) (commonBlock S m (collective n pauliZ k))
    (commonBlock S m (collective n chi k)) from he).pow_right r
  unfold SemiconjBy at p
  rw [← Matrix.mul_one (commonBlock S m (collective n chi k)^r),← inv u v hv,
      ← Matrix.mul_assoc,← p,trace_mul_cycle,inv v u hu,Matrix.one_mul]


variable (S : SchurFrame n) (m : Sector n)
def diag (n : ℕ) (f : ℕ → ℂ) : QnnOperator n := diagonal fun x => f (hammingWeight x)
lemma diag_sum (f : ℕ → ℂ) : diag n f = ∑ t ∈ range (n+1), f t • P n t := by
  ext i j
  by_cases h : i=j
  · subst j
    simp [diag,Matrix.sum_apply,P,← ite_zero_mul_ite_zero, mul_ite,wh, Nat.lt_succ_of_le (wh i)]
  · simp [diag,Matrix.sum_apply,P,diagonal_apply,h]
lemma weighted (f : ℕ → ℂ) :
    (cut S m (diag n f)).trace =
      (∑ j : Fin (blockDim n m), f (m.val+j.val)) * mass S m m.val := by
  rw [diag_sum,cut,Matrix.mul_sum,Matrix.sum_mul,trace_sum]
  simp only [Matrix.mul_smul,Matrix.smul_mul,trace_smul,smul_eq_mul]
  change (∑ t ∈ range (n+1), f t * mass S m t) = _
  have h (t : ℕ) (ht : t ∈ range (n+1)) :
      f t * mass S m t = if m.val ≤ t ∧ t ≤ n-m.val then f t * mass S m m.val else 0 := by
    rw [distribution _ _ _ (mem_range.mp ht).le,mul_ite,mul_zero]
  rw [sum_congr rfl h,← sum_filter,← Finset.sum_mul]
  congr 1
  symm
  have hm := m.isLt
  refine sum_bij (fun (j : Fin (blockDim n m)) _ => m.val+j.val) ?_ ?_ ?_ (by intros; rfl)
  · intro j _
    have g := j.isLt; unfold blockDim at g
    simp only [mem_filter,mem_range]; omega
  · intro a _ b _ he; exact Fin.ext (Nat.add_left_cancel he)
  · intro t ht
    simp only [mem_filter,mem_range] at ht
    exact ⟨⟨t-m.val, by unfold blockDim; omega⟩,mem_univ _,Nat.add_sub_of_le ht.2.1⟩
lemma massOne : mass S m m.val = 1 := by
  have g : diag n (fun _ => 1) = 1 := by ext x y; simp [diag,diagonal_apply,Matrix.one_apply]
  have e := weighted S m (fun _ => 1)
  rw [g,cut,Matrix.mul_one,rows,trace_one,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at e
  have hp : (blockDim n m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by unfold blockDim; omega)
  exact mul_left_cancel₀ hp (e.symm.trans (mul_one _).symm)
lemma formula (f : ℕ → ℂ) :
    (cut S m (diag n f)).trace = ∑ j : Fin (blockDim n m), f (m.val+j.val) := by
  rw [weighted,massOne,mul_one]
lemma diagZ (k : ℕ) : collective n pauliZ k = diag n (fun t => (krawtchouk n k t:ℂ)) := by
  ext i j; rw [PauliBasis.entry,diag,diagonal_apply]; split <;> simp_all
lemma diagSq (f : ℕ → ℂ) : diag n f * diag n f = diag n (fun t => f t ^ 2) := by
  simp [diag,diagonal_mul_diagonal,pow_two]


end SectorProof
open SectorProof
theorem solution {n : ℕ} (k : ℕ) (hk : k ≤ n)
    (S : SchurFrame n) (m : Sector n)
    (chi : Matrix Bool Bool ℂ) (hchi : chi ∈ ({pauliX, pauliY, pauliZ} : Set _)) :
    (∀ z : Qubits n, act (collective n pauliZ k) (ket z) =
      (krawtchouk n k (hammingWeight z) : ℂ) • ket z) ∧
    (commonBlock S m (collective n chi k)).trace.re =
      ∑ j : Fin (blockDim n m), krawtchouk n k (m.val + j.val) ∧
    ((commonBlock S m (collective n chi k)) ^ 2).trace.re =
      ∑ j : Fin (blockDim n m), (krawtchouk n k (m.val + j.val)) ^ 2 ∧
    centeredDelta (commonBlock S m (collective n chi k)) =
      (∑ j : Fin (blockDim n m), (krawtchouk n k (m.val + j.val)) ^ 2) -
      (∑ j : Fin (blockDim n m), krawtchouk n k (m.val + j.val)) ^ 2 /
        (blockDim n m : ℝ) := by
  let a := ∑ j : Fin (blockDim n m), krawtchouk n k (m.val + j.val)
  let b' := ∑ j : Fin (blockDim n m), (krawtchouk n k (m.val + j.val)) ^ 2
  have h1 : (commonBlock S m (collective n chi k)).trace = (a:ℂ) := by
    have h := shiftAxis S m chi hchi k 1
    rw [pow_one,pow_one] at h
    rw [h,← cutEq _ _ _ (eqCol _ _),diagZ,formula]
    simp [a]
  have h2 : ((commonBlock S m (collective n chi k)) ^ 2).trace = (b':ℂ) := by
    rw [shiftAxis S m chi hchi k 2,← cutEq _ _ _ (eqCol _ _),pow_two,
      ← cutMul _ _ _ _ (eqCol _ _),diagZ,diagSq,formula]
    simp [b']
  refine ⟨PauliBasis.eigen k,?_,?_,?_⟩
  · rw [h1,Complex.ofReal_re]
  · rw [h2,Complex.ofReal_re]
  · rw [centeredDelta,deltaPair,← pow_two,h2,h1,← pow_two,← Complex.ofReal_pow,
      ← Complex.ofReal_natCast,← Complex.ofReal_div,← Complex.ofReal_sub,Complex.ofReal_re]

end
