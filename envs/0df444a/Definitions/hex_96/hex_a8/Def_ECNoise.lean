-- Prove2me | Definitions.hex_96.hex_a8.Def_ECNoise
-- name    : ECNoise
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-12T21:17:30.999094+00:00
-- url     : https://prove2.me/theorems/96a84f7e-ed89-5d27-bf3a-38fc6f67235d
-- title:
--   Pauli noise and the joint rank bound
-- statement:
--   On $5b$ input qubits the noise channel samples finite-field multipliers, records their labels and randomizes the Pauli displacement. The average output purity bounds the regularized Holevo quantity by a number strictly below $\log_2 3$ bits. On a Bell input the joint channel has output rank at most $2^{10b+30}$, including the flag sectors.
-- source:
--   Jinzhao Wang, Entanglement cost is extensively nonadditive, manuscript, Lemma 5, p. 6, and Appendix A.4–A.5, pp. 17–19.

import Definitions.hex_27.hex_a5.Def_ECCost
import Definitions.hex_10.hex_10.Def_ECOperators
import Definitions.hex_50.hex_3b.Def_ECBase04

-- EntanglementCost.Reported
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

-- EntanglementCost.ReportPower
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

-- EntanglementCost.Binary.Noise
/-!
# Public seeds and private noise

A seed is drawn independently at every use. The channel reports the seed
and keeps the random unitary index private. We model this by putting the
public seed into both the output and the Kraus index.
-/
noncomputable section
namespace EntanglementCost.Binary
open Nonadditivity Entropy ActualConsequences Channels RegularizedHolevo
open DeterministicCatalogue SubsetCapacity Finset
open scoped Matrix

variable {F G d : Type} [Fintype F] [DecidableEq F] [Nonempty F]
  [Fintype G] [Nonempty G] [Fintype d] [DecidableEq d] [Nonempty d]

private theorem seed_nonneg (F : Type) [Fintype F] : ∀ f : F, 0 ≤ prob F f :=
  fun _ => inv_nonneg.mpr (Nat.cast_nonneg _)

def noise (U : F → G → unitary (Matrix d d ℂ)) :=
  Reported.channel (prob F) (seed_nonneg F) (prob_sum F) U

def word {n : ℕ} (U : F → G → unitary (Matrix d d ℂ))
    (h : Fin n → F) (u : Fin n → G) :
    unitary (Matrix (Fin n → d) (Fin n → d) ℂ) :=
  ⟨Moment.blockTensor (fun i => (U (h i) (u i)).val), by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    rw [Matrix.star_eq_conjTranspose,tensor_adjoint,BlockWeyl.tensor_mul]
    simpa only [← Matrix.star_eq_conjTranspose,Unitary.coe_star_mul_self] using
      (tensor_one (n:=n) (d:=d))⟩

def meanPurity {n : ℕ} (U : F → G → unitary (Matrix d d ℂ))
    (ρ : DensityMatrix (Fin n → d)) :=
  ∑ h, (Fintype.card (Fin n → d):ℝ) *
    ((KrausChannel.uniformUnitary (word U h)).output ρ).purity / (Fintype.card (Fin n → F):ℝ)

theorem noise_mixed (U : F → G → unitary (Matrix d d ℂ)) :
    ((noise U).output (maximallyMixed d)).vonNeumann =
      Real.log (Fintype.card F) + Real.log (Fintype.card d) := by
  classical
  unfold noise
  rw [Reported.mixed]
  congr 1
  have pos : (Fintype.card F:ℝ) ≠ 0 := by positivity
  simp [shannon,prob,Real.log_inv,pos]

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.NoiseRate
/-! From mean purity to the regularized Holevo bound in Appendix A.5. -/
noncomputable section
namespace EntanglementCost.Binary
open Nonadditivity Entropy ActualConsequences Channels RegularizedHolevo
open SubsetCapacity Finset
open scoped Matrix

variable {F G d : Type} [Fintype F] [DecidableEq F] [Nonempty F]
  [Fintype G] [Nonempty G] [Fintype d] [DecidableEq d] [Nonempty d]

omit [DecidableEq F] in
theorem entropy_deficit (σ : F → DensityMatrix d) (w : F → ℝ)
    (hw : ∀ a, 0 < w a) (total : ∑ a, w a = 1) (R : ℝ)
    (bound : ∑ a, w a * (Fintype.card d * (σ a).purity) ≤ Real.exp R) :
    ∑ a, w a * (Real.log (Fintype.card d) - (σ a).vonNeumann) ≤ R := by
  let P (a : F) := (Fintype.card d:ℝ) * (σ a).purity
  have hd : 0 < (Fintype.card d:ℝ) := by positivity
  have hp (a : F) : 0 < P a := mul_pos hd (σ a).purity_pos
  calc
    _ ≤ ∑ a, w a * Real.log (P a) := by
      refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (hw a).le
      rw [show Real.log (P a) = _ from Real.log_mul hd.ne' (σ a).purity_pos.ne']
      linarith only [(σ a).vonNeumann_ge_neg_log_purity]
    _ ≤ Real.log (∑ a, w a * P a) := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
      (p:=P) (fun a _ => (hw a).le) total (fun a _ => hp a)
    _ ≤ R := (Real.log_le_iff_le_exp (sum_pos (fun a _ => mul_pos (hw a) (hp a))
      univ_nonempty)).2 bound

theorem noise_bound (U : F → G → unitary (Matrix d d ℂ)) (Z : ℝ) (hz : 0 < Z)
    (bound : ∀ (n : ℕ) (ρ : DensityMatrix (Fin (n+1) → d)), meanPurity U ρ ≤ Z^(n+1)) :
    (FiniteQuantumChannel.ofKraus (noise U)).regularizedHolevo * Real.log 2 ≤ Real.log Z := by
  apply Dilation.cap_of_block_bounds
  intro n
  change (positiveTensorPower (noise U) n).holevo / Real.log 2 / (n+1:ℕ) * Real.log 2 ≤ _
  rw [div_mul_eq_mul_div,div_mul_cancel₀ _ Scalar.log_two_pos.ne']
  apply (div_le_iff₀ (by positivity)).mpr
  unfold noise
  rw [Reported.power _ _ _ U n (Equiv.refl _) (word U) (by intros; rfl)]
  apply Reported.holevo
  intro ρ
  apply entropy_deficit _ (fun h : Fin (n+1) → F => ∏ i, prob F (h i)) (fun h => prod_pos fun _ _ => inv_pos.mpr (by positivity))
    (by rw [← Fintype.prod_sum]; simp [prob_sum])
  rw [mul_comm,← Real.log_pow, Real.exp_log (pow_pos hz _)]
  have p (h : Fin (n+1) → F) : (∏ j, prob F (h j)) = (Fintype.card (Fin (n+1) → F):ℝ)⁻¹ := by
    simp [prob]
  simpa only [p,meanPurity,div_eq_inv_mul] using bound n ρ

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Attenuation
/-! The exact diagonal action on the coefficients of a joint input. -/
noncomputable section
namespace EntanglementCost.Binary
open Nonadditivity Entropy Channels DeterministicCatalogue Finset
open scoped Matrix ComplexOrder
variable {F G d V : Type} [Fintype G] [Nonempty G] [Fintype d] [DecidableEq d]

def attenuation (a : F → G → V → ℂ) (h : F) (v : V) :=
  (∑ u, a h u v) / (Fintype.card G:ℂ)

def basisWord {n : ℕ} (W : V → Matrix d d ℂ) (v : Fin n → V) :=
  Moment.blockTensor (fun i => W (v i))

omit [DecidableEq d] in
theorem word_orth [DecidableEq V] (W : V → Matrix d d ℂ)
    (orth : ∀ x y, ((W x)ᴴ * W y).trace = if x = y then (Fintype.card d:ℂ) else 0)
    {n : ℕ} (v w : Fin n → V) :
    ((basisWord W v)ᴴ * basisWord W w).trace =
      if v = w then (Fintype.card (Fin n → d):ℂ) else 0 := by
  unfold basisWord
  rw [tensor_adjoint,BlockWeyl.tensor_mul,tensor_trace]
  simp_rw [orth]
  by_cases e : v = w
  · simp [e]
  · obtain ⟨j,hj⟩ : ∃ j, v j ≠ w j := by simpa [funext_iff] using e
    rw [if_neg e]
    exact prod_eq_zero (mem_univ j) (if_neg hj)

private theorem uniform_trace {H : Type} [Fintype H] [Nonempty H]
    (U : H → unitary (Matrix d d ℂ)) (X W : Matrix d d ℂ) (a : H → ℂ)
    (act : ∀ u, (U u : Matrix d d ℂ)ᴴ * W * (U u : Matrix d d ℂ) = a u • W) :
    (((KrausChannel.uniformUnitary U).map X)*W).trace =
      ((∑ u, a u) / (Fintype.card H:ℂ)) * (X*W).trace := by
  have each (u : H) :
      ((U u : Matrix d d ℂ)*X*(U u : Matrix d d ℂ)ᴴ*W).trace = a u * (X*W).trace := by
    calc
      _ = (X*((U u : Matrix d d ℂ)ᴴ*W*(U u : Matrix d d ℂ))).trace := by
        rw [show (U u : Matrix d d ℂ)*X*(U u : Matrix d d ℂ)ᴴ*W =
          (U u : Matrix d d ℂ)*(X*((U u : Matrix d d ℂ)ᴴ*W)) by simp only [Matrix.mul_assoc]]
        rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [act]; simp
  simp only [KrausChannel.uniformUnitary,KrausChannel.randomUnitary_map,Matrix.sum_mul,
    Matrix.smul_mul,Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,each,
    Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_natCast]
  simp only [← mul_assoc,← sum_mul,← mul_sum]
  ring

theorem word_action (U : F → G → unitary (Matrix d d ℂ)) (W : V → Matrix d d ℂ)
    (a : F → G → V → ℂ) (act : ∀ h u v,
      (U h u : Matrix d d ℂ)ᴴ * W v * (U h u : Matrix d d ℂ) = a h u v • W v)
    {n : ℕ} (h : Fin n → F) (v : Fin n → V) (ρ : DensityMatrix (Fin n → d)) :
    (((KrausChannel.uniformUnitary (word U h)).output ρ).matrix * basisWord W v).trace =
      (∏ i, attenuation a (h i) (v i)) * (ρ.matrix * basisWord W v).trace := by
  have eq : (∏ i, attenuation a (h i) (v i)) =
      (∑ u : Fin n → G, ∏ j, a (h j) (u j) (v j)) / (Fintype.card (Fin n → G):ℂ) := by
    simp only [attenuation,prod_div_distrib,prod_const,card_univ,Fintype.card_fun,Nat.cast_pow]
    rw [Fintype.prod_sum]
  rw [eq,KrausChannel.output_matrix]
  apply uniform_trace
  intro u
  change (Moment.blockTensor _)ᴴ * Moment.blockTensor _ * Moment.blockTensor _ = _
  rw [tensor_adjoint,BlockWeyl.tensor_mul,BlockWeyl.tensor_mul]
  simp_rw [act]
  exact tensor_scaled _ _

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Purity
/-!
# Parseval for independent flags and an arbitrary joint input

Only the flag law and the action on the basis factor across sites.
-/
noncomputable section
namespace EntanglementCost.Binary
open Nonadditivity Entropy Channels Finset ActualConsequences
open scoped Matrix ComplexOrder
variable {F G d V : Type} [Fintype F] [Nonempty F] [Fintype G] [Nonempty G]
  [Fintype d] [DecidableEq d] [Nonempty d] [Fintype V] [DecidableEq V]

def multiplier (a : F → G → V → ℂ) (v : V) : ℝ :=
  (∑ h, Complex.normSq (attenuation a h v)) / (Fintype.card F:ℝ)

omit [Nonempty F] [Nonempty G] [Fintype V] [DecidableEq V] in
private theorem independent (a : F → G → V → ℂ) {n : ℕ} (v : Fin n → V) (x : ℝ) :
    (∑ h : Fin n → F, (∏ j, Complex.normSq (attenuation a (h j) (v j))) * x /
      (Fintype.card (Fin n → F):ℝ)) = (∏ j, multiplier a (v j)) * x := by
  simp only [multiplier,prod_div_distrib,prod_const,card_univ,Fintype.card_fun,Nat.cast_pow]
  rw [Fintype.prod_sum,← sum_div,← sum_mul]
  ring

omit [Nonempty F] in
theorem purity_formula (U : F → G → unitary (Matrix d d ℂ)) (W : V → Matrix d d ℂ)
    (a : F → G → V → ℂ) (act : ∀ h u v,
      (U h u : Matrix d d ℂ)ᴴ * W v * (U h u : Matrix d d ℂ) = a h u v • W v)
    (card : Fintype.card V = Fintype.card d ^ 2)
    (orth : ∀ x y, ((W x)ᴴ * W y).trace = if x = y then (Fintype.card d:ℂ) else 0)
    {n : ℕ} (ρ : DensityMatrix (Fin n → d)) :
    meanPurity U ρ = ∑ v : Fin n → V, (∏ j, multiplier a (v j)) *
        Complex.normSq (ρ.matrix * basisWord W v).trace := by
  have size : Fintype.card (Fin n → V) = Fintype.card (Fin n → d)^2 := by
    rw [Fintype.card_fun,Fintype.card_fun,card,← pow_mul,← pow_mul,Nat.mul_comm]
  letI : Nonempty V := Fintype.card_pos_iff.mp (by rw [card]; positivity)
  unfold meanPurity
  simp_rw [MaskedPurity.parseval (basisWord W) size (word_orth W orth),sum_div,
    word_action U W a act,Complex.normSq_mul,map_prod]
  rw [sum_comm]
  exact sum_congr rfl fun v _ => independent _ _ _

theorem noise_rate [DecidableEq F] (U : F → G → unitary (Matrix d d ℂ))
    (W : V → Matrix d d ℂ) (a : F → G → V → ℂ)
    (act : ∀ h u v, (U h u : Matrix d d ℂ)ᴴ * W v * (U h u : Matrix d d ℂ) = a h u v • W v)
    (card : Fintype.card V = Fintype.card d ^ 2)
    (orth : ∀ x y, ((W x)ᴴ * W y).trace = if x = y then (Fintype.card d:ℂ) else 0)
    (w : V → ℝ) (atten : ∀ v, multiplier a v ≤ w v) (Z : ℝ) (hz : 0 < Z)
    (moment : ∀ (n : ℕ) (ρ : DensityMatrix (Fin n → d)),
      (∑ v : Fin n → V, (∏ j, w (v j)) * Complex.normSq (ρ.matrix * basisWord W v).trace) ≤ Z^n) :
    (FiniteQuantumChannel.ofKraus (noise U)).regularizedHolevo * Real.log 2 ≤ Real.log Z := by
  apply noise_bound U Z hz
  intro n ρ
  rw [purity_formula U W a act card orth]
  refine le_trans (sum_le_sum ?_) (moment _ ρ)
  intro v _
  apply mul_le_mul_of_nonneg_right _ (Complex.normSq_nonneg _)
  refine prod_le_prod (fun i _ => ?_) fun i _ => atten (v i)
  exact div_nonneg (sum_nonneg fun _ _ => Complex.normSq_nonneg _) (Nat.cast_nonneg _)

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.HashProduct
/-! Independent blocks with different field sizes. -/
noncomputable section
namespace EntanglementCost.Binary
open Finset
variable {I V : Type} [Fintype I] [DecidableEq I]
  {F R : I → Type} [∀ i, Field (F i)] [∀ i, Fintype (F i)] [∀ i, AddCommGroup (R i)]

variable (a : V → ∀ i, F i →+ ZMod 2) (c : V → ∀ i, R i →+ ZMod 2) (L : ∀ i, F i →+ R i)

def hashCharacter (h u : ∀ i, F i) (v : V) : ℂ :=
  ∏ i, Complex.ofReal (if a v i (u i) + c v i (L i (h i*u i)) = 0 then 1 else -1)

def averageSign (i : I) (h : F i) (v : V) :=
  (∑ u : F i, if a v i u + c v i (L i (h*u)) = 0 then (1:ℝ) else -1) / Fintype.card (F i)

theorem product_signs (h : ∀ i, F i) (v : V) :
    attenuation (hashCharacter a c L) h v = ∏ i, Complex.ofReal (averageSign a c L i (h i) v) := by
  simp only [attenuation,hashCharacter,averageSign,Complex.ofReal_div,Complex.ofReal_sum,
    Complex.ofReal_natCast,prod_div_distrib,Fintype.card_pi,Nat.cast_prod]
  rw [Fintype.prod_sum]

theorem product_multiplier (v : V) :
    multiplier (hashCharacter a c L) v =
      ∏ i, ((∑ h : F i, (averageSign a c L i h v)^2) / Fintype.card (F i)) := by
  simp only [multiplier,product_signs,map_prod,Complex.normSq_ofReal,sq,
    Fintype.card_pi,Nat.cast_prod,prod_div_distrib]
  rw [Fintype.prod_sum]

theorem hash_product (onto : ∀ i, Function.Surjective (L i)) (bits : I → ℕ)
    (card : ∀ i, Fintype.card (F i) = 2^(bits i+3)) (support : V → Finset I)
    (active : ∀ v i, i ∈ support v → a v i ≠ 0 ∨ c v i ≠ 0) (v : V) :
    multiplier (hashCharacter a c L) v ≤ ∏ i ∈ support v, ((2:ℝ)^(bits i+3))⁻¹ := by
  have eq : univ.filter (fun i => i ∈ support v) = support v := by ext; simp
  conv => rhs; arg 1; rw [← eq]
  rw [product_multiplier,prod_filter]
  refine prod_le_prod (fun i _ => div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)) ?_
  intro i _
  have h : (a v i ≠ 0 ∨ c v i ≠ 0) →
      ((∑ h : F i, (averageSign a c L i h v)^2) / Fintype.card (F i)) ≤
        ((2:ℝ)^(bits i+3))⁻¹ := by
    intro ha
    have hc : (Fintype.card (F i):ℝ) = 2^(bits i+3) := by exact_mod_cast card i
    rw [← hc]
    exact hash_bound _ _ _ (onto i) ha
  split_ifs with hi
  · exact h (active v i hi)
  by_cases ha : a v i ≠ 0 ∨ c v i ≠ 0
  · exact (h ha).trans (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num)))
  push Not at ha
  simp [averageSign,ha.1,ha.2,Fintype.card_ne_zero]

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Three
/-!
# One choice of graph coordinates controls every tensor power

The seed is chosen before the Pauli representatives, the hashes and the
input. The chosen coordinates also work for the conjugate Pauli system.
-/
noncomputable section
namespace EntanglementCost.Binary
open Module Finset Nonadditivity Entropy Channels ActualConsequences
open scoped Classical Matrix
variable {b : ℕ}

def partitionSum (B : LinearMap.BilinForm K (Labels b)) :=
  ∑ u : Finset Block, ((8:ℝ)^u.card)⁻¹ *
    Real.sqrt (radCard B (selected b u.toLeft u.toRight))

def weight (v : Labels b) := ∏ i ∈ blocks v, ((2:ℝ)^(bits b i+3))⁻¹

theorem pos_sum (B : LinearMap.BilinForm K (Labels b)) : 0 < partitionSum B := by
  apply sum_pos _ univ_nonempty
  intro u _
  rw [radical_power]
  positivity

variable {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]

theorem all_inputs (even : Even b) (B : LinearMap.BilinForm K (Labels b)) (alt : B.IsAlt)
    (W : Labels b → Matrix d d ℂ) (unit : ∀ x, W x ∈ unitary (Matrix d d ℂ)) (w0 : W 0 = 1)
    (law : ∀ x y, ∃ c : ℂ, Complex.normSq c = 1 ∧ W x * W y = c • W (x+y))
    (comm : ∀ x y, W y * W x = if B x y = 0 then W x * W y else -(W x * W y))
    (n : ℕ) (ρ : DensityMatrix (Fin n → d)) :
    (∑ v : Fin n → Labels b, (∏ j, weight (v j)) *
      Complex.normSq (ρ.matrix * basisWord W v).trace) ≤ partitionSum B ^ n := by
  let S (u : Finset Block) := selected b u.toLeft u.toRight
  let r (t : Finset Block) := finrank K (LinearMap.ker (B.restrict (S t)).flip)
  have h := weighted_paulis B alt W unit w0 law comm blocks S supported (bits b)
    r (selected_size even) (fun t => radical_power B (S t)) n ρ
  have eq (t : Finset Block) :
      Real.sqrt (radCard B (S t)) = Real.sqrt ((2:ℝ)^r t) := by
    rw [radical_power,Nat.cast_pow,Nat.cast_ofNat]
  unfold partitionSum
  simp_rw [show ∀ u, Real.sqrt (radCard B (selected b u.toLeft u.toRight)) =
    Real.sqrt ((2:ℝ)^r u) from eq]
  exact h

variable {F R : Block → Type} [∀ i, Field (F i)] [∀ i, Fintype (F i)]
  [∀ i, AddCommGroup (R i)]

set_option maxHeartbeats 800000 in
theorem below_three (hb : 6 ≤ b) (even : Even b) (D : Controls b)
    (J : LinearMap.BilinForm K (Space b)) (L : Parities b)
    (dn : ∀ k, (D k).Nondegenerate) (da : ∀ k, (D k).IsAlt)
    (jn : J.Nondegenerate) (ja : J.IsAlt)
    (iso : ∀ k i v w, D k (L k i v) (L k i w) = 0) :
    ∃ h : Fin 6 → Auto (Space b),
    ∀ (W : Labels b → Matrix d d ℂ) (U : (∀ i, F i) → (∀ i, F i) → unitary (Matrix d d ℂ))
      (a : Labels b → ∀ i, F i →+ ZMod 2) (c : Labels b → ∀ i, R i →+ ZMod 2)
      (H : ∀ i, F i →+ R i),
    (∀ x, W x ∈ unitary (Matrix d d ℂ)) → W 0 = 1 →
    (∀ x y, ∃ z : ℂ, Complex.normSq z = 1 ∧ W x * W y = z • W (x+y)) →
    (∀ x y, W y * W x = if commutation D J L h x y = 0 then W x * W y else -(W x * W y)) →
    Fintype.card (Labels b) = Fintype.card d ^ 2 →
    (∀ x y, ((W x)ᴴ * W y).trace = if x = y then (Fintype.card d:ℂ) else 0) →
    (∀ i, Function.Surjective (H i)) → (∀ i, Fintype.card (F i) = 2^(bits b i+3)) →
    (∀ v i, i ∈ blocks v → a v i ≠ 0 ∨ c v i ≠ 0) →
    (∀ f u v, (U f u : Matrix d d ℂ)ᴴ * W v * (U f u : Matrix d d ℂ) =
      hashCharacter a c H f u v • W v) →
    (FiniteQuantumChannel.ofKraus (noise U)).regularizedHolevo < Scalar.log2 3 := by
  obtain ⟨h,hh⟩ := block_seed D J L hb dn jn ja iso
  refine ⟨h,?_⟩
  intro W U a c H unit w0 law comm card orth onto size active act
  let B := commutation D J L h
  have pos : 0 < partitionSum B := pos_sum B
  have rate := noise_rate U W (hashCharacter a c H) act card orth weight
    (hash_product a c H onto (bits b) size blocks active) _ pos
    (all_inputs even B (commutation_alt D J L h da ja) W unit w0 law comm)
  exact (lt_div_iff₀ Scalar.log_two_pos).mpr
    (rate.trans_lt (Real.log_lt_log pos hh))

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Displacements
/-!
# Realization of the hash signs

The desired displacement is the inverse image of a functional under
the commutation pairing. Only one private field symbol enters the sign
on each single-block observable.
-/
noncomputable section
namespace EntanglementCost.Binary
open Module Finset
open scoped Classical Matrix
variable {b : ℕ} (hb : 6 ≤ b) (even : Even b)

def first (v : Labels b) (i : Block) : Seed b i →+ K :=
  ((read hb even i v).comp (LinearMap.inl K _ _)).toAddMonoidHom

def last (v : Labels b) (i : Block) : Tail b i →+ K :=
  ((read hb even i v).comp (LinearMap.inr K _ _)).toAddMonoidHom

theorem active_field (v : Labels b) (i : Block) (hi : i ∈ blocks v) :
    first hb even v i ≠ 0 ∨ last hb even v i ≠ 0 := by
  by_contra! h
  apply (read_ne hb even v i).mpr hi
  apply LinearMap.ext
  rintro ⟨u,t⟩
  have l : read hb even i v (u,0) = 0 := DFunLike.congr_fun h.1 u
  have r : read hb even i v (0,t) = 0 := DFunLike.congr_fun h.2 t
  rw [show (u,t) = ((u,0):Alphabet b i) + (0,t) by simp,map_add,l,r,add_zero,LinearMap.zero_apply]

def point (f u : Seeds b) (i : Block) : Alphabet b i :=
  (u i,compress hb i (f i * u i))

def functional (f u : Seeds b) : Dual K (Labels b) :=
  ∑ i, (Module.Dual.eval K (Alphabet b i) (point hb f u i)).comp (read hb even i)

theorem evaluate (f u : Seeds b) (v : Labels b) :
    functional hb even f u v = ∑ i, read hb even i v (point hb f u i) := by
  rw [functional,LinearMap.sum_apply]
  rfl

private theorem sign_sum {I : Type} (t : Finset I) (x : I → K) :
    sign (∑ i ∈ t, x i) = ∏ i ∈ t, sign (x i) := by
  induction t using Finset.induction_on with
  | empty => simp [sign_zero]
  | insert i t hi ih => rw [sum_insert hi,prod_insert hi,sign_add,ih]

theorem sign_hash (f u : Seeds b) (v : Labels b) :
    sign (functional hb even f u v) =
      hashCharacter (first hb even) (last hb even) (compress hb) f u v := by
  rw [evaluate,sign_sum,hashCharacter]
  apply prod_congr rfl
  intro i _
  have eq : read hb even i v (point hb f u i) =
      first hb even v i (u i) + last hb even v i (compress hb i (f i * u i)) := by
    rw [show point hb f u i = ((u i,0):Alphabet b i) + (0,compress hb i (f i*u i)) by simp [point],
      map_add]
    rfl
  rw [eq,sign]
  split <;> simp

theorem same_block (i : Block) (f u w : Seeds b) (he : u i = w i)
    (v : Labels b) (hv : blocks v ⊆ {i}) :
    functional hb even f u v = functional hb even f w v := by
  rw [evaluate,evaluate]
  refine sum_congr rfl fun j _ => ?_
  by_cases eq : j = i
  · subst j; simp [point,he]
  · have zero : read hb even j v = 0 := by
      by_contra h
      exact eq (mem_singleton.mp (hv ((read_ne hb even v j).mp h)))
    rw [zero,LinearMap.zero_apply,LinearMap.zero_apply]

variable {d : Type} [Fintype d] [DecidableEq d]
  {B : LinearMap.BilinForm K (Labels b)} (P : Paulis B d) (nd : B.Nondegenerate)

def errors (f u : Seeds b) : unitary (Matrix d d ℂ) :=
  P.displacement nd (functional hb even f u)

theorem errors_act (f u : Seeds b) (v : Labels b) :
    (errors hb even P nd f u : Matrix d d ℂ)ᴴ * P.W v * (errors hb even P nd f u : Matrix d d ℂ) =
      hashCharacter (first hb even) (last hb even) (compress hb) f u v • P.W v := by
  rw [errors,P.conjugate,sign_hash]

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.NoiseSpec
/-! The channel properties used in the rank and capacity arguments. -/
noncomputable section
namespace EntanglementCost.Binary
open Nonadditivity ActualConsequences Entropy
open scoped Classical Matrix
variable {b : ℕ} {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
  {B : LinearMap.BilinForm K (Labels b)}

scoped instance seedFintype (b : ℕ) (i : Block) : Fintype (Seed b i) := Fintype.ofFinite _

def Companion (P : Paulis B d) (U : Seeds b → Seeds b → unitary (Matrix d d ℂ)) : Prop :=
  let Q := FiniteQuantumChannel.ofKraus (noise U)
  Fintype.card Q.Input = 2^(5*b) ∧ Fintype.card Q.Output = 2^(10*b+24) ∧
    Fintype.card Q.Environment = 2^(10*b+48) ∧
    (Q.channel.output (maximallyMixed Q.Input)).vonNeumann / Real.log 2 = 10*(b:ℝ)+24 ∧
    Q.regularizedHolevo < Scalar.log2 3 ∧
    (∀ f u, ∃ v, (U f u : Matrix d d ℂ) = P.W v) ∧
    ∀ (i : Block) (f u w : Seeds b), u i = w i → ∀ v, blocks v ⊆ {i} →
      (U f u : Matrix d d ℂ)ᴴ * P.W v * (U f u : Matrix d d ℂ) =
      (U f w : Matrix d d ℂ)ᴴ * P.W v * (U f w : Matrix d d ℂ)

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Device
/-!
# The second channel of Appendix A

The Kraus matrices are indexed by pairs of independent strings of field
elements. Only the first string is copied into the channel output.
-/
noncomputable section
namespace EntanglementCost.Binary
open Module Nonadditivity Entropy Channels ActualConsequences
open scoped Classical Matrix
variable {b : ℕ} (hb : 6 ≤ b) (even : Even b)
  {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
  {B : LinearMap.BilinForm K (Labels b)} (P : Paulis B d) (nd : B.Nondegenerate)

def device := noise (errors hb even P nd)

theorem device_rate (alt : B.IsAlt) (good : partitionSum B < 3) :
    (FiniteQuantumChannel.ofKraus (device hb even P nd)).regularizedHolevo < Scalar.log2 3 := by
  have size (i : Block) : Fintype.card (Seed b i) = 2^(bits b i+3) := by
    rw [← Nat.card_eq_fintype_card,seed_size]
  have rate := noise_rate (errors hb even P nd) P.W _ (errors_act hb even P nd) P.card P.orth
    weight (hash_product _ _ _ (onto hb) (bits b) size blocks (active_field hb even))
    _ (pos_sum B) (all_inputs even B alt P.W P.unit P.zero P.mul P.comm)
  exact (lt_div_iff₀ Scalar.log_two_pos).mpr (rate.trans_lt (Real.log_lt_log (pos_sum B) good))

omit [Nonempty d] in
theorem hilbert_size (P : Paulis B d) : Fintype.card d = 2^(5*b) := by
  have eq := P.card.symm.trans (label_card b)
  nlinarith [Nat.zero_le (Fintype.card d),Nat.zero_le (2^(5*b))]

include even in
theorem device_info (alt : B.IsAlt) (good : partitionSum B < 3) :
    let Q := FiniteQuantumChannel.ofKraus (device hb even P nd)
    Fintype.card Q.Input = 2^(5*b) ∧ Fintype.card Q.Output = 2^(10*b+24) ∧
      Fintype.card Q.Environment = 2^(10*b+48) ∧
      (Q.channel.output (maximallyMixed Q.Input)).vonNeumann / Real.log 2 = 10*(b:ℝ)+24 ∧
      Q.regularizedHolevo < Scalar.log2 3 := by
  have size : Fintype.card (Seeds b) = 2^(5*b+24) := by
    rw [← Nat.card_eq_fintype_card,seeds_size even]
  have dim := hilbert_size P
  refine ⟨dim,?_,?_,?_,device_rate hb even P nd alt good⟩
  · change Fintype.card (Seeds b × d) = _
    rw [Fintype.card_prod,size,dim,← pow_add]
    congr 1; omega
  · change Fintype.card (Seeds b × Seeds b) = _
    rw [Fintype.card_prod,size,← pow_add]
    congr 1; omega
  · change ((noise (errors hb even P nd)).output (maximallyMixed d)).vonNeumann / Real.log 2 = _
    rw [noise_mixed,size,dim,Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow]
    push_cast
    apply (div_eq_iff Scalar.log_two_pos.ne').mpr
    ring

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Companion
/-!
# A companion channel for any six isotropic parity maps

The realization in this theorem uses the same binary matrix system for
the errors, the commutation signs and the signal basis. In particular
it makes no assumption on the capacity of any input channel.
-/
noncomputable section
namespace EntanglementCost.Binary
open Nonadditivity ActualConsequences Entropy
open scoped Classical Matrix
variable {b : ℕ}

theorem fits (hb : 6 ≤ b) (even : Even b) {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]
    {B : LinearMap.BilinForm K (Labels b)} (P : Paulis B d) (nd : B.Nondegenerate)
    (alt : B.IsAlt) (good : partitionSum B < 3) :
    Companion P (errors hb even P nd) := by
  have hc := device_info hb even P nd alt good
  refine ⟨hc.1,hc.2.1,hc.2.2.1,hc.2.2.2.1,hc.2.2.2.2,?_,?_⟩
  · intro f u
    exact ⟨(B.toDual nd).symm (functional hb even f u),rfl⟩
  · intro i f u w he v hv
    rw [errors,errors,P.conjugate,P.conjugate,same_block hb even i f u w he v hv]

theorem second_channel (hb : 6 ≤ b) (even : Even b) (D : Controls b)
    (J : LinearMap.BilinForm K (Space b)) (L : Parities b)
    (dn : ∀ k, (D k).Nondegenerate) (da : ∀ k, (D k).IsAlt)
    (jn : J.Nondegenerate) (ja : J.IsAlt)
    (iso : ∀ k i v w, D k (L k i v) (L k i w) = 0) :
    ∃ (h : Fin 6 → Auto (Space b)) (R : Submodule K (Labels b))
      (P : Paulis (commutation D J L h) R)
      (U : Seeds b → Seeds b → unitary (Matrix R R ℂ)),
    Companion P U := by
  obtain ⟨h,good⟩ := block_seed D J L hb dn jn ja iso
  have alt := commutation_alt D J L h da ja
  have nd := commutation_nd D J L h da ja dn jn
  obtain ⟨R,⟨P⟩⟩ := exists_paulis _ alt nd
  exact ⟨h,R,P,errors hb even P nd,fits hb even P nd alt good⟩

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.BellAction
/-!
# Moving a real error to the other half of a Bell vector

Neither the left Kraus matrices nor their outputs need be square.
-/
noncomputable section
namespace EntanglementCost.Binary
open Nonadditivity Channels BellColumns Finset
open scoped Classical Matrix Kronecker

variable {d o V F G E : Type} [Fintype d] [DecidableEq d] [Fintype o]
  [Fintype F] [DecidableEq F] [Nonempty F] [Fintype G] [Nonempty G]
  [AddCommGroup V] [Module K V] [DecidableEq V] [Fintype V]
  {B : LinearMap.BilinForm K V} (P : Paulis B d)
  (U : F → G → unitary (Matrix d d ℂ))

def imageVector (A : Matrix o d ℂ) (t : V) (f : F) (u : G) :=
  (A ⊗ₖ (noise U).kraus (f,u)) *ᵥ amplitude P.W t

def scale (d F G : Type) [Fintype d] [Fintype F] [Fintype G] : ℂ :=
  (Real.sqrt (1 / (Fintype.card d:ℝ)):ℂ) *
    Real.sqrt ((Fintype.card F:ℝ)⁻¹ * (1 / (Fintype.card G:ℝ)))

omit [Fintype o] in
theorem moved (A : Matrix o d ℂ) (t : V) (f : F) (u : G) (v : V)
    (hu : (U f u : Matrix d d ℂ) = P.W v) (a : o) (g : F) (r : d) :
    imageVector P U A t f u (a,g,r) =
      if f = g then scale d F G * (A * (P.W t * (P.W v)ᴴ)) a r else 0 := by
  unfold imageVector
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.kronecker_apply,
    noise,Reported.channel,TensorFlags.flagged_kraus,amplitude,Pi.smul_apply,smul_eq_mul,
    Flagged.bellAmplitude,hu,Reported.mass,SubsetCapacity.prob]
  by_cases e : f = g
  · simp only [if_pos e,scale,Matrix.mul_apply,Matrix.conjTranspose_apply,P.real,mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  · simp [e]

variable [Fintype E] [DecidableEq o]

theorem sector (A : E → Matrix o d ℂ) (t : V) (f : F) (u : G) (v : V)
    (hu : (U f u : Matrix d d ℂ) = P.W v) (a b : o) (g h : F) (r s : d) :
    (∑ e, outer (imageVector P U (A e) t f u)) (a,g,r) (b,h,s) =
      if f = g ∧ f = h then (scale d F G * star (scale d F G)) *
        (((P.W t * (P.W v)ᴴ)ᴴ * observable A (Matrix.single b a 1) * (P.W t * (P.W v)ᴴ)) s r)
      else 0 := by
  simp only [Matrix.sum_apply,outer,Matrix.vecMulVec_apply,Pi.star_apply,
    fun e => moved P U (A e) t f u v hu]
  by_cases eg : f = g
  · by_cases eh : f = h
    · rw [if_pos ⟨eg,eh⟩,← entry,mul_sum]
      refine sum_congr rfl fun e _ => ?_
      rw [if_pos eg,if_pos eh,star_mul']
      ring
    · simp [eh]
  · simp [eg]

theorem same_sector (T : Set V) (A : E → Matrix o d ℂ)
    (locality : ∀ C, observable A C ∈ localSpan P T)
    (t : V) (f : F) (u w : G) (x y : V)
    (hx : (U f u : Matrix d d ℂ) = P.W x) (hy : (U f w : Matrix d d ℂ) = P.W y)
    (agree : ∀ v ∈ T, (P.W x)ᴴ * P.W v * P.W x = (P.W y)ᴴ * P.W v * P.W y) :
    ∑ e, outer (imageVector P U (A e) t f u) =
      ∑ e, outer (imageVector P U (A e) t f w) := by
  ext ⟨a,g,r⟩ ⟨b,h,s⟩
  rw [sector P U A t f u x hx,sector P U A t f w y hy,
    same_observable P T x y t agree _ (locality _)]

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.Branch
/-!
# A local branch in the Heisenberg picture

The Kraus index contains the branch and the discarded basis index.
Every observable pulled back through a branch must belong to the span
of the Paulis supported on that block.
-/
noncomputable section
namespace EntanglementCost.Binary
open Nonadditivity Channels
open scoped Classical Matrix
variable {b : ℕ} {d o : Type} [Fintype d] [DecidableEq d] [Fintype o]
  {B : LinearMap.BilinForm K (Labels b)}
  {E : Block → Type} [∀ i, Fintype (E i)]

def LocalBranches (P : Paulis B d) (T : KrausChannel d o (Σ i, E i)) : Prop :=
  ∀ i C, observable (fun k => T.kraus ⟨i,k⟩) C ∈ localSpan P {v | blocks v ⊆ {i}}

end EntanglementCost.Binary

end

-- EntanglementCost.Binary.JointRank
/-! The joint Bell-basis rank bound by grouping errors within each branch. -/
noncomputable section
namespace EntanglementCost.Binary
open Nonadditivity Channels BellColumns Finset
open scoped Classical Matrix Kronecker
variable {b : ℕ} {d o : Type} [Fintype d] [DecidableEq d] [Nonempty d]
  [Fintype o] [DecidableEq o] {B : LinearMap.BilinForm K (Labels b)}
  {E : Block → Type} [∀ i, Fintype (E i)]

theorem rank_budget (even : Even b) (size : ∀ i, Fintype.card (E i) = 2^(5*b-bits b i)) :
    ∑ i, Fintype.card (E i) * (Fintype.card (Seeds b) * Fintype.card (Seed b i)) =
      2^(10*b+30) := by
  have card : Fintype.card (Seeds b) = 2^(5*b+24) := by
    rw [← Nat.card_eq_fintype_card,seeds_size even]
  have each (i : Block) :
      Fintype.card (E i) * (Fintype.card (Seeds b) * Fintype.card (Seed b i)) =
        2^(10*b+27) := by
    rw [size,card,← Nat.card_eq_fintype_card,seed_size,← pow_add,← pow_add]
    have le : bits b i ≤ b := by cases i <;> simp [bits]; omega
    congr 1; omega
  simp only [each,sum_const,card_univ,smul_eq_mul]
  rw [show Fintype.card Block = 2^3 by simp [Block],← pow_add]
  congr 1; omega

theorem joint_rank (even : Even b) (P : Paulis B d)
    (U : Seeds b → Seeds b → unitary (Matrix d d ℂ)) (comp : Companion P U)
    (T : KrausChannel d o (Σ i, E i)) (loc : LocalBranches P T)
    (size : ∀ i, Fintype.card (E i) = 2^(5*b-bits b i)) :
    ∃ A : unitary (Matrix (d × d) (d × d) ℂ),
      ∀ j, ((T.tensor (noise U)).output (column A j)).matrix.rank ≤ 2^(10*b+30) := by
  let e : (d × d) ≃ Labels b := Fintype.equivOfCardEq (by rw [Fintype.card_prod,P.card,sq])
  have unit := BellReadout.bell_columns_unitary (P.W ∘ e) (by
    intro a c
    simp only [Function.comp_apply,P.orth,e.injective.eq_iff])
  refine ⟨⟨_,unit⟩,fun j => ?_⟩
  let t := e j
  let X (i : Block) (k : E i) := T.kraus ⟨i,k⟩
  let v := fun i k => imageVector P U (X i k) t
  let rep (i : Block) (y : Seed b i) : Seeds b := Function.update 0 i y
  have heq : ((T.tensor (noise U)).output (input P.W P.orth t)).matrix =
      ∑ k : Σ i, E i, ∑ z : Seeds b × Seeds b, outer (v k.1 k.2 z.1 z.2) := by
    simp only [KrausChannel.output_matrix,KrausChannel.map,Fintype.sum_prod_type,
      input,projector,KrausChannel.tensor,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,
      outer,v,X,imageVector,Matrix.star_mulVec]
  change ((T.tensor (noise U)).output (input P.W P.orth t)).matrix.rank ≤ _
  rw [heq,← rank_budget even size]
  apply group_hidden v id rep (fun i y => Function.update_self i y 0)
  intro i f u w he
  obtain ⟨_,_,_,_,_,mem,act⟩ := comp
  obtain ⟨x,hx⟩ := mem f u
  obtain ⟨y,hy⟩ := mem f w
  apply same_sector P U _ (X i) (loc i) t f u w x y hx hy
  intro z hz
  simpa only [hx,hy] using act i f u w he z hz

end EntanglementCost.Binary

end


