-- Prove2me | Definitions.hex_5a.hex_57.Def_MarkovScatteringCharged_WickTransfer
-- name    : MarkovScatteringCharged_WickTransfer
-- status  : Definition
-- author  : @jleeg
-- created : 2026-11-30T04:49:38.109213+00:00
-- url     : https://prove2.me/theorems/5a57e38d-00df-5903-963c-59573b66d7c2
-- title:
--   Shared-site coefficient context · WickTransfer
-- statement:
--   Source context from the finite shared-site cubic model and its supporting definitions and checked lemmas.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/WickTransfer.lean

import Definitions.hex_96.hex_d7.Def_MarkovScatteringCharged_FourPhase
import Mathlib.Data.Finset.Max

/-! At finite regulator a prescribed ordered word of field slots has a finite
Wick expansion. A Markov step pairs the first remaining slot with a partner.
The four-phase readout accounts for complex covariance and Grassmann signs. -/

namespace MarkovScattering.WickTransfer
noncomputable section
variable {n : ℕ}
abbrev Slots (n : ℕ) := Finset (Fin n)
abbrev Pairing (n : ℕ) := List (Fin n × Fin n)

def rest (S : Slots n) (x y : Fin n) : Slots n := (S.erase x).erase y

/-- The sign for moving an odd partner across the unpaired odd slots to its
left. The covariance can set mixed-parity contractions to zero. -/
def factor (odd : Fin n → Bool) (C : Fin n → Fin n → ℂ) (S : Slots n) (x y : Fin n) : ℂ :=
  C x y * (if odd y then (-1 : ℂ) ^ (S.filter (fun z => x < z ∧ z < y ∧ odd z = true)).card else 1)

private theorem rest_strict {S : Slots n} {x : Fin n} (hx : x ∈ S) (y : Fin n) : (rest S x y).card < S.card :=
  lt_of_le_of_lt (Finset.card_le_card (Finset.erase_subset _ _)) (Finset.card_lt_card (Finset.erase_ssubset hx))

/-- Enumerate perfect matching histories canonically by their least remaining slot. -/
def pairings (S : Slots n) : Finset (Pairing n) :=
  if h : S.Nonempty then
    let x := S.min' h
    (S.erase x).biUnion fun y => (pairings (rest S x y)).image (List.cons (x,y))
  else {[]}
termination_by S.card
decreasing_by exact rest_strict (S.min'_mem h) _

def endpoints : Pairing n → List (Fin n)
  | [] => []
  | (x,y) :: tail => x :: y :: endpoints tail

/-- Every generated history uses every labelled slot exactly once. -/
theorem pairing_covers (S : Slots n) (t : Pairing n) (ht : t ∈ pairings S) :
    (endpoints t).Nodup ∧ (endpoints t).toFinset = S := by
  by_cases hs : S.Nonempty
  · rw [pairings,dif_pos hs] at ht
    obtain ⟨y,hy,mem⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨tail,htail,rfl⟩ := Finset.mem_image.mp mem
    let x := S.min' hs
    have hx := S.min'_mem hs
    have hxy : x ≠ y := (Finset.mem_erase.mp hy).1.symm
    obtain ⟨nd,cover⟩ := pairing_covers (rest S x y) tail htail
    have hx' : x ∉ endpoints tail := by
      rw [← List.mem_toFinset,cover]
      exact fun h => Finset.notMem_erase _ _ (Finset.mem_erase.mp h).2
    have hy' : y ∉ endpoints tail := by
      rw [← List.mem_toFinset,cover]
      exact Finset.notMem_erase _ _
    constructor
    · exact List.nodup_cons.mpr ⟨fun e => (List.mem_cons.mp e).elim hxy hx',List.nodup_cons.mpr ⟨hy',nd⟩⟩
    · simp only [endpoints,List.toFinset_cons]
      change insert x (insert y (endpoints tail).toFinset) = S
      rw [cover,rest,Finset.insert_erase hy,Finset.insert_erase hx]
  · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hs
    rw [pairings,dif_neg (by simp)] at ht
    obtain rfl := Finset.mem_singleton.mp ht
    simp [endpoints]
termination_by S.card
decreasing_by exact rest_strict (S.min'_mem hs) _

def agrees (p : Fin n → Fin n) (t : Pairing n) : Prop := ∀ e ∈ t, p e.1 = e.2 ∧ p e.2 = e.1

/-- Conversely, every fixed-point-free pairing involution on the slots has
one and only one history. The partner map is specified independently of the enumeration. -/
theorem unique_history (p : Fin n → Fin n) (S : Slots n)
    (hp : ∀ x ∈ S, p x ∈ S ∧ p x ≠ x ∧ p (p x) = x) :
    ∃! t, t ∈ pairings S ∧ agrees p t := by
  by_cases hs : S.Nonempty
  · let x := S.min' hs
    have hx := S.min'_mem hs
    obtain ⟨hy,hyx,hinv⟩ := hp x hx
    have hy' := Finset.mem_erase.mpr ⟨hyx,hy⟩
    have hrest (z) (hz : z ∈ rest S x (p x)) :
        p z ∈ rest S x (p x) ∧ p z ≠ z ∧ p (p z) = z := by
      obtain ⟨hne,hz'⟩ := Finset.mem_erase.mp hz
      obtain ⟨hnx,hzS⟩ := Finset.mem_erase.mp hz'
      obtain ⟨hzp,hzneq,hzi⟩ := hp z hzS
      have h₁ : p z ≠ x := fun he => hne (hzi.symm.trans (congrArg p he))
      have h₂ : p z ≠ p x := fun he => hnx (hzi.symm.trans ((congrArg p he).trans hinv))
      exact ⟨Finset.mem_erase.mpr ⟨h₂,Finset.mem_erase.mpr ⟨h₁,hzp⟩⟩,hzneq,hzi⟩
    obtain ⟨u,⟨hu,agr⟩,uniq⟩ := unique_history p (rest S x (p x)) hrest
    refine ⟨(x,p x)::u, ⟨?_,?_⟩, ?_⟩
    · rw [pairings,dif_pos hs]
      exact Finset.mem_biUnion.mpr ⟨p x,hy',Finset.mem_image.mpr ⟨u,hu,rfl⟩⟩
    · intro e he
      obtain rfl | h := List.mem_cons.mp he
      · exact ⟨rfl,hinv⟩
      · exact agr e h
    · rintro t ⟨ht,at'⟩
      rw [pairings,dif_pos hs] at ht
      obtain ⟨v,_,ht'⟩ := Finset.mem_biUnion.mp ht
      obtain ⟨tail,htail,rfl⟩ := Finset.mem_image.mp ht'
      have hv : p x = v := (at' _ (List.mem_cons_self ..)).1
      subst v
      rw [uniq tail ⟨htail,fun e he => at' e (List.mem_cons_of_mem _ he)⟩]
  · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp hs
    rw [pairings,dif_neg (by simp)]
    refine ⟨[],⟨by simp,by simp [agrees]⟩,?_⟩
    exact fun t h => Finset.mem_singleton.mp h.1
termination_by S.card
decreasing_by exact rest_strict (S.min'_mem hs) _

def weight (odd : Fin n → Bool) (C : Fin n → Fin n → ℂ) (S : Slots n) : Pairing n → ℂ
  | [] => 1
  | (x,y) :: t => factor odd C S x y * weight odd C (rest S x y) t

def wick (odd : Fin n → Bool) (C : Fin n → Fin n → ℂ) (S : Slots n) : ℂ :=
  ∑ t ∈ pairings S, weight odd C S t

theorem wick_empty (odd : Fin n → Bool) (C : Fin n → Fin n → ℂ) : wick odd C ∅ = 1 := by
  rw [wick,pairings]; simp [weight]

theorem wick_expand (odd : Fin n → Bool) (C : Fin n → Fin n → ℂ) (S : Slots n) (hs : S.Nonempty) :
    wick odd C S = ∑ y ∈ S.erase (S.min' hs), factor odd C S (S.min' hs) y * wick odd C (rest S (S.min' hs) y) := by
  let x := S.min' hs
  rw [wick,pairings,dif_pos hs,Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro y _
    rw [Finset.sum_image]
    · simp only [weight,wick,Finset.mul_sum]
    · exact fun _ _ _ _ h => (List.cons.inj h).2
  · intro y _ z _ hn
    apply Finset.disjoint_left.mpr
    intro t ht hu
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨v,_,hv⟩ := Finset.mem_image.mp hu
    exact hn (congrArg Prod.snd (List.cons.inj hv).1.symm)

def transfer (odd : Fin n → Bool) (C : Fin n → Fin n → ℂ) (S T : Slots n) : ℂ :=
  if hs : S.Nonempty then ∑ y ∈ S.erase (S.min' hs),
    if rest S (S.min' hs) y = T then factor odd C S (S.min' hs) y else 0
  else 0

def terminal (S : Slots n) : ℂ := if S = ∅ then 1 else 0

private theorem act_transfer (odd : Fin n → Bool) (C : Fin n → Fin n → ℂ)
    (S : Slots n) (hs : S.Nonempty) (f : Slots n → ℂ) :
    FourPhase.act (transfer odd C) f S =
      ∑ y ∈ S.erase (S.min' hs), factor odd C S (S.min' hs) y * f (rest S (S.min' hs) y) := by
  simp only [FourPhase.act,transfer,dif_pos hs,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

theorem apply_pairs (odd : Fin n → Bool) (C : Fin n → Fin n → ℂ) (k : ℕ) (S : Slots n)
    (hk : S.card = 2*k) :
    FourPhase.applyWord terminal (List.replicate k (transfer odd C)) S = wick odd C S := by
  induction k generalizing S with
  | zero =>
    obtain rfl := Finset.card_eq_zero.mp (by simpa using hk)
    simp [terminal,FourPhase.applyWord,wick_empty]
  | succ k ih =>
    have hs := Finset.card_pos.mp (by omega : 0 < S.card)
    rw [List.replicate_succ,FourPhase.applyWord,act_transfer odd C S hs,wick_expand odd C S hs]
    apply Finset.sum_congr rfl
    intro y hy
    rw [ih]
    unfold rest
    rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem (S.min'_mem hs), hk]
    omega

/-- The complex Wick sum of an arbitrary even slot set, with every local
pair selected only when reached. The supplied data are the parities and two-point
covariances. The normalization is fixed before running the chain. -/
theorem wick_from_markov (odd : Fin n → Bool) (C : Fin n → Fin n → ℂ) (k : ℕ) (S : Slots n)
    (hk : S.card = 2*k) :
    let A := transfer odd C
    (FourPhase.scale A : ℂ)^k * FourPhase.observeWord (FourPhase.lift terminal) (List.replicate k A) (S,0) =
      wick odd C S := by
  dsimp only
  rw [FourPhase.observe_word,apply_pairs odd C k S hk]
  simp only [List.map_replicate,List.prod_replicate,FourPhase.phase,Matrix.cons_val_zero,one_mul]
  exact mul_div_cancel₀ _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (FourPhase.scale_pos _).ne'))

end
end MarkovScattering.WickTransfer


