-- Prove2me | Definitions.hex_06.hex_ec.Def_KCF_ZBX_1
-- name    : KCF_ZBX_1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T04:24:51.574277+00:00
-- url     : https://prove2.me/theorems/06ec744c-898c-4bbf-ab39-24af1be85954
-- title:
--   Zamir's bounded-degree list colouring: combinatorics and first RAM phases
-- statement:
--   Combinatorial core of Zamir's $(\alpha,\Delta)$-bounded list-colouring algorithm and the first phases of its RAM implementation. For a graph $G$ on $n$ vertices with lists $L$ it defines colourability of a vertex subset, independent sets, residual lists after a precolouring, the inclusion–exclusion quantity $H(A,S)=\sum_{T\subseteq S}(-1)^{|T|}h(T)$ for an independent set $S\subseteq A$, the greedy independent set of low-degree vertices, the threshold family $V_0(d)=\{u: |N(u)\cap S|>d\}$, the greedy disjoint subfamily, and the score $|S'|-C|V_0(d)|$ with range $D=4^{\Delta'(C\Delta'+1)}$. It proves that $H(A,S)>0$ iff $L$ colours $A$, Zamir's removal lemma (some $1\le d\le D$ has score $\ge |S|/D$), the counting bound $\sum_{V\subseteq U}2^{|T_S(V)|}\le 2^{|U|}(2-2^{-\Delta'})^{|S|}$ and the final arithmetic $k^{v_0}2^{n-v_0-s'}(2-2^{-\Delta'})^{s'}\le C_0^n$ with $C_0<2$. The RAM part specifies parsing of the encoding and the phases computing degrees, the greedy independent set, degrees into $S$, the best threshold, the vertex classes, and the mixed-radix decoding of precolourings.
--
--   **Formalization Note** This file is part of a machine-checked library for the RAM-model algorithm of Theorem 3.5; it bundles definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Zamir, Breaking the 2^n barrier for 5-coloring and 6-coloring (ICALP 2021), Theorem 1.3, as Theorem 3.5 of Zamir et al., k-Coloring is Faster than Computing the Chromatic Number, arXiv:2607.25973, p. 10

import Mathlib
import Definitions.hex_7a.hex_ab.Def_KColoringFaster_ListBootstrap_Instances
import Definitions.hex_3a.hex_51.Def_KCF_C38X1
import Definitions.hex_73.hex_c3.Def_KCF_TBX_1

section
open Classical

namespace KColoringFaster.ListBootstrap.ZD

open Finset

variable {n : ℕ} (G : SimpleGraph (Fin n)) (L : Fin n → Finset ℕ)

noncomputable def nbr (v : Fin n) : Finset (Fin n) := univ.filter (G.Adj v)

def ColorableOn (A : Finset (Fin n)) : Prop :=
  ∃ c : Fin n → ℕ, (∀ u ∈ A, c u ∈ L u) ∧ ∀ u ∈ A, ∀ v ∈ A, G.Adj u v → c u ≠ c v

def IndepSet (I : Finset (Fin n)) : Prop := ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v

noncomputable def resL (V0 : Finset (Fin n)) (c : Fin n → ℕ) (u : Fin n) : Finset ℕ :=
  L u \ ((V0.filter fun z => G.Adj u z).image c)

noncomputable def palA (A : Finset (Fin n)) : Finset ℕ := A.biUnion L

noncomputable def Bset (U T : Finset (Fin n)) : Finset (Finset (Fin n)) :=
  U.powerset.filter fun V => ∀ s ∈ T, (V ∩ nbr G s).Nonempty

noncomputable def Dset (U : Finset (Fin n)) (j : ℕ) : Finset (Fin n) := U.filter fun v => j ∈ L v

noncomputable def beta (U : Finset (Fin n)) (j : ℕ) (V T : Finset (Fin n)) : ℕ :=
  ((V ∩ Dset L U j).powerset.filter fun I => IndepSet G I ∧ ∀ s ∈ T, (I ∩ nbr G s).Nonempty).card

noncomputable def Sj (S : Finset (Fin n)) (j : ℕ) : Finset (Fin n) := S.filter fun s => j ∈ L s

noncomputable def hval (A S T : Finset (Fin n)) : ℤ :=
  ∑ V ∈ (A \ S).powerset, (-1 : ℤ) ^ ((A \ S).card - V.card) *
    ∏ j ∈ palA L A, (beta G L (A \ S) j V (T ∩ Sj L S j) : ℤ)

noncomputable def Hval (A S : Finset (Fin n)) : ℤ :=
  ∑ T ∈ S.powerset, (-1 : ℤ) ^ T.card * hval G L A S T

noncomputable def gInd (cand : Finset (Fin n)) : ℕ → Finset (Fin n)
  | 0 => ∅
  | m + 1 =>
    if h : m < n then
      if (⟨m, h⟩ : Fin n) ∈ cand ∧ ∀ u ∈ gInd cand m, ¬ G.Adj u ⟨m, h⟩ then
        insert ⟨m, h⟩ (gInd cand m) else gInd cand m
    else gInd cand m

noncomputable def degS (S : Finset (Fin n)) (u : Fin n) : ℕ := (S.filter fun s => G.Adj s u).card

noncomputable def V0d (S : Finset (Fin n)) (d : ℕ) : Finset (Fin n) :=
  univ.filter fun u => d < degS G S u

noncomputable def gDis (S X : Finset (Fin n)) : ℕ → Finset (Fin n)
  | 0 => ∅
  | m + 1 =>
    if h : m < n then
      if (⟨m, h⟩ : Fin n) ∈ S ∧ ∀ s ∈ gDis S X m, Disjoint (nbr G s \ X) (nbr G ⟨m, h⟩ \ X) then
        insert ⟨m, h⟩ (gDis S X m) else gDis S X m
    else gDis S X m

noncomputable def score (S : Finset (Fin n)) (C d : ℕ) : ℤ :=
  ((gDis G S (V0d G S d) n).card : ℤ) - C * (V0d G S d).card

def Dval (Δ' C : ℕ) : ℕ := 4 ^ (Δ' * (C * Δ' + 1))

noncomputable def hvalP (P : Finset ℕ) (A S T : Finset (Fin n)) : ℤ :=
  ∑ V ∈ (A \ S).powerset, (-1 : ℤ) ^ ((A \ S).card - V.card) *
    ∏ j ∈ P, (beta G L (A \ S) j V (T ∩ Sj L S j) : ℤ)

noncomputable def HvalP (P : Finset ℕ) (A S : Finset (Fin n)) : ℤ :=
  ∑ T ∈ S.powerset, (-1 : ℤ) ^ T.card * hvalP G L P A S T

end KColoringFaster.ListBootstrap.ZD
end

section
open Classical

namespace KColoringFaster.ZB
open KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc CongruencyTU KColoringFaster.RAM

structure Cx where
  I : ListInstance
  W : ℕ

namespace Cx
variable (cx : Cx)
noncomputable def L : ℕ := (encList cx.I).length
noncomputable def iB : ℕ := inBase cx.L
noncomputable def Z : ℕ := cx.iB + cx.L + 16
noncomputable def ar (j i : ℕ) : ℕ := cx.Z + j * cx.L + i
theorem iB_eq : cx.iB = 16 * cx.L + 64 := rfl
theorem Z_eq : cx.Z = 17 * cx.L + 80 := by unfold Z; rw [iB_eq]; ring
theorem L_eq : cx.L = offN cx.I cx.I.n := encList_length cx.I
theorem L_ge : 1 + cx.I.n * cx.I.n ≤ cx.L := by
  rw [L_eq]; have := offN_mono cx.I 0 cx.I.n (Nat.zero_le _); rw [offN_zero] at this; exact this
theorem n_le_L : cx.I.n ≤ cx.L := by have := L_ge cx; nlinarith
theorem offN_lt (v : ℕ) (hv : v < cx.I.n) : offN cx.I v + 1 + szN cx.I v ≤ cx.L := by
  rw [← offN_succ, L_eq]; exact offN_mono cx.I _ _ hv
theorem eN_le (v : ℕ) (hv : v ≤ cx.I.n) : eN cx.I v + v + 1 ≤ cx.L := by
  have h1 := offN_mono cx.I v cx.I.n hv
  simp only [offN_eq] at h1
  rw [L_eq, offN_eq]; nlinarith
theorem NE_le : NE cx.I + 1 ≤ cx.L := by
  rw [NE_eq]; have := eN_le cx cx.I.n le_rfl; omega
end Cx

def AR (j : ℕ) (e : Ex) : Ex := .add (.add (.v 22) (.mul (.c j) (.v 16))) e

def ADJ (i j : ℕ) : Ex := .rd (.add (.add (.add (.v 17) (.c 1)) (.mul (.v i) (.v 21))) (.v j))

theorem AR_depth (j : ℕ) (e : Ex) : (AR j e).depth = max 3 (e.depth + 1) := by
  simp [AR, Ex.depth]

structure Base (cx : Cx) (σ : ℕ → ℤ) : Prop where
  h16 : σ 16 = cx.L
  h17 : σ 17 = cx.iB
  h18 : σ 18 = cx.iB + cx.L
  h21 : σ 21 = cx.I.n
  h22 : σ 22 = cx.Z
  hin : ∀ j < cx.L, σ (cx.iB + j) = (encList cx.I).getD j 0

def Wr (cx : Cx) (a : ℕ) : Prop := (23 ≤ a ∧ a < 64) ∨ cx.Z ≤ a

theorem Base.upd {cx : Cx} {σ : ℕ → ℤ} (h : Base cx σ) (a : ℕ) (z : ℤ) (ha : Wr cx a) :
    Base cx (Function.update σ a z) := by
  have := cx.iB_eq; have hZ : cx.Z = cx.iB + cx.L + 16 := rfl
  unfold Wr at ha
  refine ⟨?_, ?_, ?_, ?_, ?_, fun j hj => ?_⟩
  · rw [Function.update_of_ne (by omega)]; exact h.h16
  · rw [Function.update_of_ne (by omega)]; exact h.h17
  · rw [Function.update_of_ne (by omega)]; exact h.h18
  · rw [Function.update_of_ne (by omega)]; exact h.h21
  · rw [Function.update_of_ne (by omega)]; exact h.h22
  · rw [Function.update_of_ne (by omega)]; exact h.hin j hj

theorem Base.transfer {cx : Cx} {σ σ' : ℕ → ℤ} (h : Base cx σ) (hf : ∀ a, ¬ Wr cx a → σ' a = σ a) :
    Base cx σ' := by
  have := cx.iB_eq; have hZ : cx.Z = cx.iB + cx.L + 16 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, fun j hj => ?_⟩
  · rw [hf _ (by unfold Wr; omega)]; exact h.h16
  · rw [hf _ (by unfold Wr; omega)]; exact h.h17
  · rw [hf _ (by unfold Wr; omega)]; exact h.h18
  · rw [hf _ (by unfold Wr; omega)]; exact h.h21
  · rw [hf _ (by unfold Wr; omega)]; exact h.h22
  · rw [hf _ (by unfold Wr; omega)]; exact h.hin j hj

theorem AR_eval {cx : Cx} {σ : ℕ → ℤ} (h : Base cx σ) (j : ℕ) (e : Ex) (i : ℕ) (he : e.eval σ = i) :
    ((AR j e).eval σ).toNat = cx.ar j i := by
  simp only [AR, Ex.eval, h.h22, h.h16, he, Cx.ar]; push_cast; omega

theorem ADJ_eval {cx : Cx} {σ : ℕ → ℤ} (h : Base cx σ) (ri rj i j : ℕ) (hi : σ ri = i)
    (hj : σ rj = j) (hi' : i < cx.I.n) (hj' : j < cx.I.n) :
    (ADJ ri rj).eval σ = if adjN cx.I i j then 1 else 0 := by
  have hL := cx.L_ge
  have hij : i * cx.I.n + j < cx.I.n * cx.I.n := by nlinarith
  have ea : ((σ 17 + 1 + σ ri * σ 21 + σ rj : ℤ)).toNat = cx.iB + (1 + i * cx.I.n + j) := by
    rw [h.h17, hi, h.h21, hj]; push_cast; omega
  simp only [ADJ, Ex.eval, ea]
  rw [h.hin _ (by omega), encList_adj cx.I i j hi' hj']
  by_cases hA : cx.I.G.Adj ⟨i, hi'⟩ ⟨j, hj'⟩
  · rw [if_pos hA, if_pos (show adjN cx.I i j from ⟨hi', hj', hA⟩)]
  · rw [if_neg hA, if_neg (show ¬ adjN cx.I i j from fun ⟨_, _, h'⟩ => hA h')]

theorem nab {z : ℤ} {N : ℕ} (h0 : 0 ≤ z) (h : z < (N : ℤ)) : z.natAbs < N := by
  have := Int.natAbs_of_nonneg h0; omega

def RoomA (cx : Cx) : Prop := cx.Z + 64 * cx.L + 64 < 2 ^ cx.W

def INIT : St := .seq (.asg 21 (.rd (.v 17))) (.seq (.asg 22 (.add (.v 18) (.c 16)))
  (.seq (.asg 23 (.c 0)) (.seq (.asg 25 (.c 0))
    (.asg 51 (.add (.add (.v 17) (.c 1)) (.mul (.v 21) (.v 21)))))))

def PKB : St := .seq (.wr (AR 11 (.v 23)) (.v 45))
  (.seq (.wr (AR 12 (.v 23)) (.rd (.add (.add (.v 51) (.c 1)) (.v 46))))
    (.asg 23 (.add (.v 23) (.c 1))))

def PVB : St := .seq (.wr (AR 0 (.v 45)) (.v 51)) (.seq (.asg 52 (.rd (.v 51)))
  (.seq (.wr (AR 1 (.v 45)) (.v 52)) (.seq (St.ifEq (.v 52) (.c 0) (.asg 25 (.c 1)) .skip)
    (.seq (St.forL 46 (.v 52) PKB) (.asg 51 (.add (.add (.v 51) (.c 1)) (.v 52)))))))

def PARSE : St := .seq INIT (St.forL 45 (.v 21) PVB)

structure PA (cx : Cx) (v m : ℕ) (σ : ℕ → ℤ) : Prop where
  off : ∀ u < v, σ (cx.ar 0 u) = cx.iB + offN cx.I u
  sz : ∀ u < v, σ (cx.ar 1 u) = szN cx.I u
  own : ∀ e < m, σ (cx.ar 11 e) = own cx.I e
  col : ∀ e < m, σ (cx.ar 12 e) = val cx.I e

def PX (cx : Cx) (a : ℕ) : Prop :=
  a = 23 ∨ a = 25 ∨ a = 45 ∨ a = 46 ∨ a = 51 ∨ a = 52 ∨
    (cx.ar 0 0 ≤ a ∧ a < cx.ar 2 0) ∨ (cx.ar 11 0 ≤ a ∧ a < cx.ar 13 0)

theorem PX_wr {cx : Cx} {a : ℕ} (h : PX cx a) : Wr cx a := by
  unfold PX Cx.ar at h; unfold Wr; omega

def EmpOK (cx : Cx) (v : ℕ) (z : ℤ) : Prop := z = if ∃ u < v, szN cx.I u = 0 then 1 else 0

def PIv (cx : Cx) (σ0 : ℕ → ℤ) (v : ℕ) (σ : ℕ → ℤ) : Prop :=
  Base cx σ ∧ (∀ a, ¬ PX cx a → a ≠ 21 → a ≠ 22 → σ a = σ0 a) ∧ σ 51 = cx.iB + offN cx.I v ∧
    σ 23 = eN cx.I v ∧ PA cx v (eN cx.I v) σ ∧ EmpOK cx v (σ 25)

def PIk (cx : Cx) (σ0 : ℕ → ℤ) (v k : ℕ) (σ : ℕ → ℤ) : Prop :=
  Base cx σ ∧ (∀ a, ¬ PX cx a → a ≠ 21 → a ≠ 22 → σ a = σ0 a) ∧ σ 45 = v ∧
    σ 51 = cx.iB + offN cx.I v ∧ σ 52 = szN cx.I v ∧ σ 23 = eN cx.I v + k ∧
    PA cx (v + 1) (eN cx.I v + k) σ ∧ EmpOK cx (v + 1) (σ 25)

theorem PA.upd {cx : Cx} {v m : ℕ} {σ : ℕ → ℤ} (h : PA cx v m σ) (hv : v ≤ cx.L) (hm : m ≤ cx.L)
    (a : ℕ) (z : ℤ)
    (ha : ¬ (cx.ar 0 0 ≤ a ∧ a < cx.ar 0 v) ∧ ¬ (cx.ar 1 0 ≤ a ∧ a < cx.ar 1 v) ∧
      ¬ (cx.ar 11 0 ≤ a ∧ a < cx.ar 11 m) ∧ ¬ (cx.ar 12 0 ≤ a ∧ a < cx.ar 12 m)) :
    PA cx v m (Function.update σ a z) := by
  unfold Cx.ar at ha
  refine ⟨fun u hu => ?_, fun u hu => ?_, fun e he => ?_, fun e he => ?_⟩
  · rw [Function.update_of_ne (by unfold Cx.ar; omega)]; exact h.off u hu
  · rw [Function.update_of_ne (by unfold Cx.ar; omega)]; exact h.sz u hu
  · rw [Function.update_of_ne (by unfold Cx.ar; omega)]; exact h.own e he
  · rw [Function.update_of_ne (by unfold Cx.ar; omega)]; exact h.col e he

def EV (W : ℕ) (σ : ℕ → ℤ) (e : Ex) (z : ℤ) : Prop := e.ok W σ ∧ e.eval σ = z

namespace EV
variable {W : ℕ} {σ : ℕ → ℤ}

theorem c {z : ℤ} (h : z.natAbs < 2 ^ W) : EV W σ (.c z) z := ⟨h, rfl⟩
theorem cN {z : ℕ} (h : z < 2 ^ W) : EV W σ (.c (z : ℤ)) (z : ℤ) :=
  ⟨show ((z : ℤ)).natAbs < 2 ^ W by simpa using h, rfl⟩
theorem one (h : 1 < 2 ^ W) : EV W σ (.c 1) ((1 : ℕ) : ℤ) := ⟨show (1 : ℤ).natAbs < 2 ^ W by simpa using h, rfl⟩
theorem v {r : ℕ} {z : ℤ} (h16 : 16 ≤ r) (h : σ r = z) : EV W σ (.v r) z := ⟨h16, h⟩
theorem add {a b : Ex} {x y : ℤ} (ha : EV W σ a x) (hb : EV W σ b y) (h : (x + y).natAbs < 2 ^ W) :
    EV W σ (.add a b) (x + y) := ⟨⟨ha.1, hb.1, by rw [ha.2, hb.2]; exact h⟩, by simp [Ex.eval, ha.2, hb.2]⟩
theorem sub {a b : Ex} {x y : ℤ} (ha : EV W σ a x) (hb : EV W σ b y) (h : (x - y).natAbs < 2 ^ W) :
    EV W σ (.sub a b) (x - y) := ⟨⟨ha.1, hb.1, by rw [ha.2, hb.2]; exact h⟩, by simp [Ex.eval, ha.2, hb.2]⟩
theorem mul {a b : Ex} {x y : ℤ} (ha : EV W σ a x) (hb : EV W σ b y) (h : (x * y).natAbs < 2 ^ W) :
    EV W σ (.mul a b) (x * y) := ⟨⟨ha.1, hb.1, by rw [ha.2, hb.2]; exact h⟩, by simp [Ex.eval, ha.2, hb.2]⟩
theorem div {a b : Ex} {x y : ℤ} (ha : EV W σ a x) (hb : EV W σ b y) (h : (x / y).natAbs < 2 ^ W) :
    EV W σ (.div a b) (x / y) := ⟨⟨ha.1, hb.1, by rw [ha.2, hb.2]; exact h⟩, by simp [Ex.eval, ha.2, hb.2]⟩
theorem mod {a b : Ex} {x y : ℤ} (ha : EV W σ a x) (hb : EV W σ b y) (h : (x % y).natAbs < 2 ^ W) :
    EV W σ (.mod a b) (x % y) := ⟨⟨ha.1, hb.1, by rw [ha.2, hb.2]; exact h⟩, by simp [Ex.eval, ha.2, hb.2]⟩
theorem addN {a b : Ex} {x y : ℕ} (ha : EV W σ a x) (hb : EV W σ b y) (h : x + y < 2 ^ W) :
    EV W σ (.add a b) ((x + y : ℕ) : ℤ) := by
  have := add ha hb (by rw [← Nat.cast_add, Int.natAbs_natCast]; exact h); push_cast; exact this
theorem mulN {a b : Ex} {x y : ℕ} (ha : EV W σ a x) (hb : EV W σ b y) (h : x * y < 2 ^ W) :
    EV W σ (.mul a b) ((x * y : ℕ) : ℤ) := by
  have := mul ha hb (by rw [← Nat.cast_mul, Int.natAbs_natCast]; exact h); push_cast; exact this
theorem subN {a b : Ex} {x y : ℕ} (ha : EV W σ a x) (hb : EV W σ b y) (hxy : y ≤ x) (h : x < 2 ^ W) :
    EV W σ (.sub a b) ((x - y : ℕ) : ℤ) := by
  have := sub ha hb (by rw [← Nat.cast_sub hxy, Int.natAbs_natCast]; omega); rw [Nat.cast_sub hxy]; exact this
theorem rd {a : Ex} {A : ℕ} {z : ℤ} (ha : EV W σ a A) (h16 : 16 ≤ A) (h : σ A = z) : EV W σ (.rd a) z :=
  ⟨⟨ha.1, by rw [ha.2]; exact_mod_cast h16⟩, by simp [Ex.eval, ha.2, h]⟩
theorem eq {e : Ex} {z z' : ℤ} (h : EV W σ e z) (he : z = z') : EV W σ e z' := he ▸ h
end EV

theorem EV_AR {cx : Cx} {σ : ℕ → ℤ} (hB : Base cx σ) {e : Ex} {i j : ℕ} (he : EV cx.W σ e i)
    (hb : cx.ar j i < 2 ^ cx.W) : EV cx.W σ (AR j e) (cx.ar j i) := by
  have hZ := cx.Z_eq; have hL := cx.L_ge
  have h1 : EV cx.W σ (.v 22) (cx.Z : ℕ) := EV.v (by norm_num) hB.h22
  have h2 : EV cx.W σ (.mul (.c (j : ℤ)) (.v 16)) ((j * cx.L : ℕ) : ℤ) :=
    EV.mulN (EV.cN (by unfold Cx.ar at hb; nlinarith)) (EV.v (by norm_num) hB.h16)
      (by unfold Cx.ar at hb; omega)
  have := EV.addN (EV.addN h1 h2 (by unfold Cx.ar at hb; omega)) he (by unfold Cx.ar at hb; omega)
  unfold AR Cx.ar; exact this

theorem EV_ADJ {cx : Cx} {σ : ℕ → ℤ} (hB : Base cx σ) (ri rj i j : ℕ) (h16 : 16 ≤ ri ∧ 16 ≤ rj)
    (hi : σ ri = i) (hj : σ rj = j) (hi' : i < cx.I.n) (hj' : j < cx.I.n) (hR : cx.Z < 2 ^ cx.W) :
    EV cx.W σ (ADJ ri rj) (if adjN cx.I i j then 1 else 0) := by
  have hL := cx.L_ge; have hZ := cx.Z_eq; have hiB := cx.iB_eq
  have hij : i * cx.I.n + j < cx.I.n * cx.I.n := by nlinarith
  have a1 : EV cx.W σ (.add (.add (.add (.v 17) (.c 1)) (.mul (.v ri) (.v 21))) (.v rj))
      ((cx.iB + 1 + i * cx.I.n + j : ℕ) : ℤ) :=
    EV.addN (EV.addN (EV.addN (EV.v (by norm_num) hB.h17) (EV.one (by omega)) (by omega))
      (EV.mulN (EV.v h16.1 hi) (EV.v (by norm_num) hB.h21) (by omega)) (by omega))
      (EV.v h16.2 hj) (by omega)
  exact ⟨(EV.rd a1 (by omega) rfl).1, ADJ_eval hB ri rj i j hi hj hi' hj'⟩

theorem SHT.wrV {W : ℕ} {a v : Ex} {P Q : (ℕ → ℤ) → Prop} (hda : a.depth ≤ 16) (hdv : v.depth ≤ 15)
    (h : ∀ σ, P σ → ∃ (A : ℕ) (z : ℤ), EV W σ a A ∧ EV W σ v z ∧ 16 ≤ A ∧ Q (Function.update σ A z)) :
    SHT W (.wr a v) P Q (a.size + v.size + 1) := by
  apply SHT.wr hda hdv
  intro σ hσ
  obtain ⟨A, z, ⟨ha1, ha2⟩, ⟨hv1, hv2⟩, h16, hQ⟩ := h σ hσ
  refine ⟨ha1, hv1, by rw [ha2]; exact_mod_cast h16, ?_⟩
  rw [ha2, hv2]; simpa using hQ

theorem SHT.asgV {W : ℕ} {i : ℕ} {e : Ex} {P Q : (ℕ → ℤ) → Prop} (hd : e.depth ≤ 16)
    (h : ∀ σ, P σ → 16 ≤ i ∧ ∃ z : ℤ, EV W σ e z ∧ Q (Function.update σ i z)) :
    SHT W (.asg i e) P Q (e.size + 1) := by
  apply SHT.asg hd
  intro σ hσ
  obtain ⟨h16, z, ⟨h1, h2⟩, hQ⟩ := h σ hσ
  exact ⟨h16, h1, by rw [h2]; exact hQ⟩

theorem SHT.pin {W : ℕ} {s : St} {P Q : (ℕ → ℤ) → Prop} {T : ℕ}
    (h : ∀ σ0, P σ0 → SHT W s (· = σ0) Q T) : SHT W s P Q T := fun σ hσ => h σ hσ σ rfl

theorem upd_ne {σ : ℕ → ℤ} {a b : ℕ} {z : ℤ} (h : b ≠ a) : Function.update σ a z b = σ b :=
  Function.update_of_ne h _ _

theorem pkb_ht (cx : Cx) (hR : RoomA cx) (σ0 : ℕ → ℤ) (v k : ℕ) (hv : v < cx.I.n)
    (hk : k < szN cx.I v) :
    SHT cx.W PKB (fun σ => PIk cx σ0 v k σ ∧ σ 46 = k) (fun σ => PIk cx σ0 v (k + 1) σ ∧ σ 46 = k)
      PKB.cost := by
  unfold RoomA at hR
  have hZ := cx.Z_eq; have hiB := cx.iB_eq
  have hoff := cx.offN_lt v hv
  have heN := cx.eN_le (v + 1) hv; rw [eN_succ] at heN
  obtain ⟨hval, hown⟩ := ents_at cx.I v k hv hk
  have hcol := encList_col cx.I v k hv hk
  have hnL := cx.n_le_L
  set e := eN cx.I v + k with he

  let P1 : (ℕ → ℤ) → Prop := fun σ => (PIk cx σ0 v k σ ∧ σ 46 = k) ∧ σ (cx.ar 11 e) = v
  let P2 : (ℕ → ℤ) → Prop := fun σ => P1 σ ∧ σ (cx.ar 12 e) = colN cx.I v k
  have s1 : SHT cx.W (.wr (AR 11 (.v 23)) (.v 45)) (fun σ => PIk cx σ0 v k σ ∧ σ 46 = k) P1
      ((AR 11 (.v 23)).size + (Ex.v 45).size + 1) := by
    apply SHT.wrV (by simp [AR, Ex.depth]) (by simp [Ex.depth])
    rintro σ ⟨⟨hB, hfr, h45, h51, h52, h23, hPA, hE⟩, h46⟩
    refine ⟨cx.ar 11 e, v, EV_AR hB (EV.v (by norm_num) h23) (by unfold Cx.ar; omega),
      EV.v (by norm_num) h45, by unfold Cx.ar; omega, ?_⟩
    have hn : ∀ a, a < cx.Z → a ≠ cx.ar 11 e := fun a ha => by unfold Cx.ar; omega
    refine ⟨⟨⟨hB.upd _ _ (Or.inr (by unfold Cx.ar; omega)), fun a ha h1 h2 => ?_,
      by rw [upd_ne (hn _ (by omega))]; exact h45, by rw [upd_ne (hn _ (by omega))]; exact h51,
      by rw [upd_ne (hn _ (by omega))]; exact h52, by rw [upd_ne (hn _ (by omega))]; exact h23,
      hPA.upd (by omega) (by omega) _ _ (by unfold Cx.ar; omega),
      by rw [upd_ne (hn _ (by omega))]; exact hE⟩, by rw [upd_ne (hn _ (by omega))]; exact h46⟩,
      Function.update_self _ _ _⟩
    rw [upd_ne (by unfold PX Cx.ar at ha; unfold Cx.ar; omega)]; exact hfr a ha h1 h2
  have s2 : SHT cx.W (.wr (AR 12 (.v 23)) (.rd (.add (.add (.v 51) (.c 1)) (.v 46)))) P1 P2
      ((AR 12 (.v 23)).size + (Ex.rd (.add (.add (.v 51) (.c 1)) (.v 46))).size + 1) := by
    apply SHT.wrV (by simp [AR, Ex.depth]) (by simp [Ex.depth])
    rintro σ ⟨⟨⟨hB, hfr, h45, h51, h52, h23, hPA, hE⟩, h46⟩, h11⟩
    have hrd : EV cx.W σ (.rd (.add (.add (.v 51) (.c 1)) (.v 46))) (colN cx.I v k : ℤ) :=
      EV.rd (EV.addN (EV.addN (EV.v (by norm_num) h51) (EV.one (by omega)) (by omega))
        (EV.v (by norm_num) h46) (by omega)) (by omega)
        (by rw [show cx.iB + offN cx.I v + 1 + k = cx.iB + (offN cx.I v + 1 + k) by ring,
          hB.hin _ (by omega), hcol])
    refine ⟨cx.ar 12 e, colN cx.I v k, EV_AR hB (EV.v (by norm_num) h23) (by unfold Cx.ar; omega),
      hrd, by unfold Cx.ar; omega, ?_⟩
    have hn : ∀ a, a < cx.Z → a ≠ cx.ar 12 e := fun a ha => by unfold Cx.ar; omega
    refine ⟨⟨⟨⟨hB.upd _ _ (Or.inr (by unfold Cx.ar; omega)), fun a ha h1 h2 => ?_,
      by rw [upd_ne (hn _ (by omega))]; exact h45, by rw [upd_ne (hn _ (by omega))]; exact h51,
      by rw [upd_ne (hn _ (by omega))]; exact h52, by rw [upd_ne (hn _ (by omega))]; exact h23,
      hPA.upd (by omega) (by omega) _ _ (by unfold Cx.ar; omega),
      by rw [upd_ne (hn _ (by omega))]; exact hE⟩, by rw [upd_ne (hn _ (by omega))]; exact h46⟩,
      by rw [upd_ne (by unfold Cx.ar; omega)]; exact h11⟩, Function.update_self _ _ _⟩
    rw [upd_ne (by unfold PX Cx.ar at ha; unfold Cx.ar; omega)]; exact hfr a ha h1 h2
  have s3 : SHT cx.W (.asg 23 (.add (.v 23) (.c 1))) P2
      (fun σ => PIk cx σ0 v (k + 1) σ ∧ σ 46 = k) ((Ex.add (.v 23) (.c 1)).size + 1) := by
    apply SHT.asgV (by simp [Ex.depth])
    rintro σ ⟨⟨⟨⟨hB, hfr, h45, h51, h52, h23, hPA, hE⟩, h46⟩, h11⟩, h12⟩
    refine ⟨by norm_num, ((e + 1 : ℕ) : ℤ), EV.addN (EV.v (by norm_num) h23) (EV.one (by omega)) (by omega), ?_⟩
    have hPA3 : PA cx (v + 1) (eN cx.I v + (k + 1)) σ := by
      refine ⟨hPA.off, hPA.sz, fun e' he' => ?_, fun e' he' => ?_⟩
      · rcases Nat.lt_or_ge e' e with h' | h'
        · exact hPA.own e' h'
        · obtain rfl : e' = e := by omega
          rw [h11, hown]
      · rcases Nat.lt_or_ge e' e with h' | h'
        · exact hPA.col e' h'
        · obtain rfl : e' = e := by omega
          rw [h12, hval]
    refine ⟨⟨hB.upd _ _ (Or.inl (by omega)), fun a ha h1 h2 => ?_,
      by rw [upd_ne (by omega)]; exact h45, by rw [upd_ne (by omega)]; exact h51,
      by rw [upd_ne (by omega)]; exact h52, by rw [Function.update_self, he]; push_cast; ring,
      hPA3.upd (by omega) (by omega) _ _ (by unfold Cx.ar; omega),
      by rw [upd_ne (by omega)]; exact hE⟩, by rw [upd_ne (by omega)]; exact h46⟩
    rw [upd_ne (by unfold PX at ha; omega)]; exact hfr a ha h1 h2
  exact (SHT.seq s1 (SHT.seq s2 s3)).cost_le (by simp [PKB, St.cost, AR, Ex.size])

def Fr (σ0 : ℕ → ℤ) (S : ℕ → Prop) (σ : ℕ → ℤ) : Prop := ∀ a, ¬ S a → σ a = σ0 a

namespace Fr
variable {σ0 σ σ1 : ℕ → ℤ} {S S' : ℕ → Prop}
theorem rfl' : Fr σ0 S σ0 := fun _ _ => rfl
theorem upd (h : Fr σ0 S σ) {a : ℕ} (ha : S a) (z : ℤ) : Fr σ0 S (Function.update σ a z) :=
  fun b hb => by rw [Function.update_of_ne (by rintro rfl; exact hb ha)]; exact h b hb
theorem mono (h : Fr σ0 S σ) (hS : ∀ a, S a → S' a) : Fr σ0 S' σ :=
  fun a ha => h a (fun h' => ha (hS a h'))
theorem trans (h1 : Fr σ0 S σ1) (h2 : Fr σ1 S σ) : Fr σ0 S σ := fun a ha => (h2 a ha).trans (h1 a ha)
theorem base {cx : Cx} (hB : Base cx σ0) (h : Fr σ0 S σ) (hS : ∀ a, S a → Wr cx a) : Base cx σ :=
  hB.transfer (fun a ha => h a (fun hs => ha (hS a hs)))
end Fr

def Arr (cx : Cx) (j N : ℕ) (f : ℕ → ℤ) (σ : ℕ → ℤ) : Prop := ∀ i < N, σ (cx.ar j i) = f i

namespace Arr
variable {cx : Cx} {j N : ℕ} {f : ℕ → ℤ} {σ σ0 : ℕ → ℤ}
theorem fr {S : ℕ → Prop} (h : Arr cx j N f σ0) (hF : Fr σ0 S σ) (hS : ∀ i < N, ¬ S (cx.ar j i)) :
    Arr cx j N f σ := fun i hi => (hF _ (hS i hi)).trans (h i hi)
theorem upd (h : Arr cx j N f σ) {a : ℕ} (ha : ∀ i < N, a ≠ cx.ar j i) (z : ℤ) :
    Arr cx j N f (Function.update σ a z) := fun i hi => by
  rw [Function.update_of_ne (fun e => ha i hi e.symm)]; exact h i hi
theorem snoc (h : Arr cx j N f σ) {z : ℤ} (hz : z = f N) :
    Arr cx j (N + 1) f (Function.update σ (cx.ar j N) z) := fun i hi => by
  rcases Nat.lt_or_ge i N with h' | h'
  · rw [Function.update_of_ne (by unfold Cx.ar; omega)]; exact h i h'
  · obtain rfl : i = N := by omega
    rw [Function.update_self, hz]
theorem mono {N' : ℕ} (h : Arr cx j N f σ) (hN : N' ≤ N) : Arr cx j N' f σ := fun i hi => h i (by omega)
end Arr

def Sl (cx : Cx) (j a : ℕ) : Prop := cx.ar j 0 ≤ a ∧ a < cx.ar (j + 1) 0

theorem Sl_ar (cx : Cx) {j i : ℕ} (hi : i < cx.L) : Sl cx j (cx.ar j i) := by
  unfold Sl Cx.ar; constructor <;> nlinarith

theorem not_Sl_ar (cx : Cx) {j j' i : ℕ} (hi : i < cx.L) (h : j ≠ j') : ¬ Sl cx j' (cx.ar j i) := by
  unfold Sl Cx.ar; rintro ⟨h1, h2⟩
  rcases Nat.lt_or_gt_of_ne h with h | h
  · have : (j + 1) * cx.L ≤ j' * cx.L := Nat.mul_le_mul_right _ h
    nlinarith
  · have : (j' + 1) * cx.L ≤ j * cx.L := Nat.mul_le_mul_right _ h
    nlinarith

theorem Sl_wr (cx : Cx) {j a : ℕ} (h : Sl cx j a) : Wr cx a := by
  unfold Sl Cx.ar at h; unfold Wr; right; omega

theorem HT.loopV {W : ℕ} {x y : ℕ} {body : Code} (Inv : ℕ → (ℕ → ℤ) → Prop) (Tb : ℕ → ℕ)
    (hstop : ∀ r, Inv 0 r → ¬ r x ≤ r y) (hgo : ∀ k r, Inv (k + 1) r → r x ≤ r y)
    (hbody : ∀ k, HT W body (Inv (k + 1)) (Inv k) (Tb k)) :
    ∀ k, HT W (.loop x y body) (Inv k) (Inv 0) (∑ i ∈ Finset.range k, (Tb i + 2) + 2) := by
  intro k
  induction k with
  | zero =>
    intro c m hm
    exact ⟨m.tick.tick, .loopF x y body m (hstop _ hm), hm, by simp [MS.tick], rfl⟩
  | succ k ih =>
    intro c m hm
    obtain ⟨m1, e1, r1, c1, k1⟩ := hbody k c m.tick hm
    obtain ⟨m2, e2, r2, c2, k2⟩ := ih c m1.tick r1
    refine ⟨m2, .loopT x y body m m1 m2 (hgo k _ hm) e1 e2, r2, ?_, ?_⟩
    · simp [MS.tick] at c1 c2; rw [Finset.sum_range_succ]; omega
    · rw [k2]; simp [MS.tick, k1]

theorem SHT.loopV {W : ℕ} {a b : Ex} {s : St} (Inv : ℕ → (ℕ → ℤ) → Prop) (Tb : ℕ → ℕ)
    (hda : a.depth ≤ 16) (hdb : b.depth ≤ 15)
    (hok : ∀ k σ, Inv k σ → a.ok W σ ∧ b.ok W σ)
    (hstop : ∀ σ, Inv 0 σ → ¬ a.eval σ ≤ b.eval σ)
    (hgo : ∀ k σ, Inv (k + 1) σ → a.eval σ ≤ b.eval σ)
    (hbody : ∀ k, SHT W s (Inv (k + 1)) (Inv k) (Tb k)) (k : ℕ) :
    SHT W (.loop a b s) (Inv k) (Inv 0)
      (a.size + b.size + (∑ i ∈ Finset.range k, (Tb i + (a.size + b.size) + 2) + 2)) := by
  intro σ hσ
  obtain ⟨hoa, hob⟩ := hok k σ hσ
  let I' : ℕ → (ℕ → ℤ) → Prop := fun k r =>
    ∃ σ, Inv k σ ∧ A16 σ r ∧ r 0 = a.eval σ ∧ r 1 = b.eval σ
  have hl := HT.loopV (W := W) (x := 0) (y := 1)
    (body := .seq s.code (.seq (cexp a 0) (cexp b 1))) I' (fun k => Tb k + (a.size + b.size))
    (fun r ⟨σ, hI, _, h0, h1⟩ => by rw [h0, h1]; exact hstop σ hI)
    (fun k r ⟨σ, hI, _, h0, h1⟩ => by rw [h0, h1]; exact hgo k σ hI)
    (fun k => by
      apply HT.exists_pre; intro σ1
      apply HT.of_forall; rintro r0 ⟨hI, hA, _, _⟩
      refine ((hbody k σ1 hI).pre (fun r e => by rw [e]; exact hA)).seq (T2 := a.size + b.size) ?_
      apply HT.exists_pre; intro σ2
      apply HT.of_forall; rintro r1 ⟨hI2, hA2⟩
      obtain ⟨hoa2, hob2⟩ := hok k σ2 hI2
      exact ((SHT.cexp01 a b σ2 hda hdb hoa2 hob2).pre (fun r e => by rw [e]; exact hA2)).post
        (fun r ⟨hA3, h0, h1⟩ => ⟨σ2, hI2, hA3, h0, h1⟩)) k
  refine (SHT.cexp01 a b σ hda hdb hoa hob).seq ?_
  refine (hl.mono (fun r ⟨hA, h0, h1⟩ => ⟨σ, hσ, hA, h0, h1⟩)
    (fun r ⟨σ', hI, hA, _⟩ => ⟨σ', hI, hA⟩) le_rfl)

def forCostV (N S : ℕ) (Tb : ℕ → ℕ) : ℕ :=
  2 + (1 + (S + 2) + (∑ j ∈ Finset.range N, (Tb j + 4 + (1 + (S + 2)) + 2) + 2))

theorem SHT.forLV {W : ℕ} {i : ℕ} {hi : Ex} {body : St} {P : (ℕ → ℤ) → Prop} (N : ℕ)
    (Inv : ℕ → (ℕ → ℤ) → Prop) (Tb : ℕ → ℕ)
    (h16 : 16 ≤ i) (hdi : hi.depth ≤ 14) (hN : N + 2 < 2 ^ W)
    (hP : ∀ σ, P σ → Inv 0 (Function.update σ i 0))
    (hInv : ∀ j σ, j ≤ N → Inv j σ → hi.ok W σ ∧ hi.eval σ = N)
    (hupd : ∀ j σ (z : ℤ), Inv j σ → Inv j (Function.update σ i z))
    (hbody : ∀ j, j < N → SHT W body (fun σ => Inv j σ ∧ σ i = j)
      (fun σ => Inv (j + 1) σ ∧ σ i = j) (Tb j)) :
    SHT W (St.forL i hi body) P (fun σ => Inv N σ ∧ σ i = N) (forCostV N hi.size Tb) := by
  have hW0 : W ≠ 0 := by rintro rfl; simp at hN
  have h1 : SHT W (.asg i (.c 0)) P (fun σ => Inv 0 σ ∧ σ i = 0) (1 + 1) := by
    apply SHT.asg (by simp [Ex.depth])
    intro σ hσ
    exact ⟨h16, by simp [Ex.ok], hP σ hσ, by simp [Ex.eval]⟩
  let LI : ℕ → (ℕ → ℤ) → Prop := fun k σ => k ≤ N ∧ Inv (N - k) σ ∧ σ i = ((N - k : ℕ) : ℤ)
  have hl := SHT.loopV (W := W) (a := .v i) (b := .sub hi (.c 1))
    (s := .seq body (.asg i (.add (.v i) (.c 1))))
    LI (fun k => Tb (N - (k + 1)) + 4) (by simp [Ex.depth]) (by simp [Ex.depth]; omega)
    (fun k σ hh => by
      obtain ⟨hk, hI, _⟩ := hh
      obtain ⟨ho, he⟩ := hInv (N - k) σ (by omega) hI
      refine ⟨h16, ho, by simp [Ex.ok, hW0], ?_⟩
      simp only [Ex.eval, he]
      have : (N : ℤ) - 1 = ((N - 1 : ℕ) : ℤ) ∨ N = 0 := by omega
      rcases this with h | h
      · rw [h]; simp; omega
      · subst h; simp [hW0])
    (fun σ hh => by
      obtain ⟨hk, hI, hi'⟩ := hh
      obtain ⟨_, he⟩ := hInv (N - 0) σ (by omega) hI
      simp only [Ex.eval, he, hi']; push_cast; omega)
    (fun k σ hh => by
      obtain ⟨hk, hI, hi'⟩ := hh
      obtain ⟨_, he⟩ := hInv (N - (k + 1)) σ (by omega) hI
      simp only [Ex.eval, he, hi']; push_cast; omega)
    (fun k => by
      intro σ0 hh
      obtain ⟨hk, hI, hi'⟩ := hh
      have hb := hbody (N - (k + 1)) (by omega)
      have hinc : SHT W (.asg i (.add (.v i) (.c 1)))
          (fun σ => Inv (N - (k + 1) + 1) σ ∧ σ i = ((N - (k + 1) : ℕ) : ℤ)) (LI k) 4 := by
        apply SHT.asg (by simp [Ex.depth])
        rintro σ ⟨hI', hi''⟩
        refine ⟨h16, ⟨h16, by simp [Ex.ok, hW0], ?_⟩, by omega, ?_, ?_⟩
        · simp only [Ex.eval, hi'']; push_cast
          have : ((N - (k + 1) : ℕ) : ℤ) + 1 = ((N - (k + 1) + 1 : ℕ) : ℤ) := by push_cast; ring
          rw [this, Int.natAbs_natCast]; omega
        · have := hupd _ σ (Ex.eval σ ((Ex.v i).add (Ex.c 1))) hI'
          rwa [show N - (k + 1) + 1 = N - k by omega] at this
        · simp only [Function.update_self, Ex.eval, hi'']; push_cast; try omega
      exact (SHT.seq hb hinc) σ0 ⟨hI, hi'⟩) N
  have h2 := hl.mono (P' := fun σ => Inv 0 σ ∧ σ i = 0) (Q' := fun σ => Inv N σ ∧ σ i = N)
    (fun σ ⟨hI, hi'⟩ => ⟨le_rfl, by simpa using hI, by simpa using hi'⟩)
    (fun σ ⟨_, hI, hi'⟩ => ⟨by simpa using hI, by simpa using hi'⟩) le_rfl
  refine (SHT.seq h1 h2).mono (fun _ h => h) (fun _ h => h) (le_of_eq ?_)
  simp only [forCostV, Ex.size]
  have : ∑ i ∈ Finset.range N, (Tb (N - (i + 1)) + 4 + (1 + (hi.size + 1 + 1)) + 2) =
      ∑ j ∈ Finset.range N, (Tb j + 4 + (1 + (hi.size + 2)) + 2) := by
    rw [← Finset.sum_range_reflect]; apply Finset.sum_congr rfl; intro j hj
    simp at hj; rw [show N - (N - 1 - j + 1) = j by omega]
  rw [this]

theorem forCostV_le {N S : ℕ} {Tb : ℕ → ℕ} {B : ℕ} (h : ∀ j < N, Tb j ≤ B) :
    forCostV N S Tb ≤ N * (B + S + 9) + S + 7 := by
  unfold forCostV
  have : ∑ j ∈ Finset.range N, (Tb j + 4 + (1 + (S + 2)) + 2) ≤ ∑ j ∈ Finset.range N, (B + S + 9) :=
    Finset.sum_le_sum fun j hj => by have := h j (Finset.mem_range.1 hj); omega
  simp at this; omega

theorem forCost_le' (N S Tb : ℕ) : forCost N S Tb = N * (Tb + S + 9) + S + 7 := by
  unfold forCost; ring

end KColoringFaster.ZB
end

section
open Classical

namespace KColoringFaster.ZB
open KColoringFaster.ListBootstrap KColoringFaster.RAM

def RA (j r : ℕ) : Ex := .rd (AR j (.v r))

def WA (j r : ℕ) (v : Ex) : St := .wr (AR j (.v r)) v

def BIT (x p : Ex) : Ex := .mod (.div x p) (.c 2)

def EQT (t : ℕ) (a b : Ex) : St := St.ifEq a b (.asg t (.c 1)) (.asg t (.c 0))

def P2 (r : ℕ) : Ex := RA 18 r

def FIRSTB : St := .seq (.asg 37 (.c 1)) (.seq
  (St.forL 36 (.v 35) (St.ifEq (RA 12 36) (RA 12 35) (.asg 37 (.c 0)) .skip)) (WA 13 35 (.v 37)))
def FIRST : St := St.forL 35 (.v 23) FIRSTB

def DEGI : St := .seq (.asg 37 (.c 0)) (St.forL 36 (.v 21) (.asg 37 (.add (.v 37) (ADJ 35 36))))
def DEG : St := St.forL 35 (.v 21) (.seq DEGI (WA 2 35 (.v 37)))

def GINDI (Δ' : ℕ) : St := .seq (.ite (RA 2 35) (.c Δ') (.asg 37 (.c 1)) (.asg 37 (.c 0)))
  (St.forL 36 (.v 35) (.asg 37 (.mul (.v 37) (.sub (.c 1) (.mul (RA 3 36) (ADJ 36 35))))))
def GIND (Δ' : ℕ) : St := St.forL 35 (.v 21) (.seq (GINDI Δ') (WA 3 35 (.v 37)))

def DEGSI : St := .seq (.asg 37 (.c 0))
  (St.forL 36 (.v 21) (.asg 37 (.add (.v 37) (.mul (RA 3 36) (ADJ 36 35)))))
def DEGS : St := St.forL 35 (.v 21) (.seq DEGSI (WA 4 35 (.v 37)))

def GDU : St := .seq (.ite (RA 4 42) (.v 38) (.asg 43 (.c 1)) (.asg 43 (.c 0)))
  (.seq (.asg 44 (.mul (RA 6 41) (.mul (ADJ 41 42) (ADJ 39 42))))
    (.asg 40 (.mul (.v 40) (.sub (.c 1) (.mul (.v 44) (.v 43))))))
def GDI : St := .seq (.asg 40 (RA 3 39)) (St.forL 41 (.v 39) (St.forL 42 (.v 21) GDU))
def GDIS : St := St.forL 39 (.v 21) (.seq GDI (WA 6 39 (.v 40)))

def CNTK : St := .seq (.asg 49 (.c 0)) (St.forL 35 (.v 21) (.asg 49 (.add (.v 49) (RA 6 35))))
def CNTV : St := .seq (.asg 50 (.c 0))
  (St.forL 35 (.v 21) (.ite (RA 4 35) (.v 38) .skip (.asg 50 (.add (.v 50) (.c 1)))))
def BESTB (C : ℕ) : St := St.seqs [.asg 38 (.add (.v 48) (.c 1)), GDIS, CNTK, CNTV,
  .asg 51 (.sub (.v 49) (.mul (.c C) (.v 50))),
  .ite (.v 51) (.v 47) .skip (.seq (.asg 47 (.v 51)) (.asg 26 (.v 38)))]
def BEST (C D : ℕ) : St := St.seqs [.asg 26 (.c 1),
  .asg 47 (.sub (.mul (.c (-(C : ℤ))) (.v 21)) (.c 1)), St.forL 48 (.c D) (BESTB C)]

def CLSI : St := .ite (RA 4 35) (.v 38)
  (St.ifEq (RA 6 35) (.c 1) (.asg 40 (.c 1)) (.asg 40 (.c 0))) (.asg 40 (.c 2))
def FINAL : St := St.seqs [.asg 38 (.v 26), GDIS, St.forL 35 (.v 21) (.seq CLSI (WA 5 35 (.v 40)))]

def LIST (c : ℤ) (j r : ℕ) : St := .seq (.asg r (.c 0))
  (St.forL 35 (.v 21) (St.ifEq (RA 5 35) (.c c) (.seq (.wr (AR j (.v r)) (.v 35))
    (.asg r (.add (.v r) (.c 1)))) .skip))

def POW : St := .seq (.wr (AR 18 (.c 0)) (.c 1))
  (St.forL 35 (.v 21) (.wr (AR 18 (.add (.v 35) (.c 1))) (.mul (.c 2) (P2 35))))

def PRODS : St := .seq (.asg 30 (.c 1))
  (St.forL 35 (.v 29) (.asg 30 (.mul (.v 30) (.rd (AR 1 (RA 21 35))))))

def SETUP : St := St.seqs [LIST 0 14 27, LIST 1 16 28, LIST 2 21 29, POW,
  .asg 32 (P2 27), .asg 36 (.add (.v 28) (.v 27)), .asg 34 (P2 36), PRODS,
  .asg 33 (.add (.v 22) (.mul (.c 64) (.v 16))), .asg 31 (.c 0)]

def DECB : St := St.seqs [.asg 36 (RA 21 35), .asg 37 (RA 1 36), .asg 38 (.mod (.v 54) (.v 37)),
  .asg 54 (.div (.v 54) (.v 37)), WA 22 35 (.rd (.add (.add (RA 0 36) (.c 1)) (.v 38)))]
def DEC : St := .seq (.asg 54 (.v 53)) (St.forL 35 (.v 29) DECB)

def PRPB : St := St.seqs [.asg 38 (RA 21 35), .asg 39 (RA 21 36), EQT 40 (RA 22 35) (RA 22 36),
  .asg 55 (.mul (.v 55) (.sub (.c 1) (.mul (ADJ 38 39) (.v 40))))]
def PROPER : St := .seq (.asg 55 (.c 1)) (St.forL 35 (.v 29) (St.forL 36 (.v 29) PRPB))

def INRB : St := St.seqs [.asg 39 (RA 21 36), EQT 40 (RA 22 36) (RA 12 35),
  .asg 41 (.mul (.v 41) (.sub (.c 1) (.mul (ADJ 39 38) (.v 40))))]
def INR : St := St.forL 35 (.v 23) (.seq (St.seqs [.asg 41 (.c 1), .asg 38 (RA 11 35),
  St.forL 36 (.v 29) INRB]) (WA 24 35 (.v 41)))

def NEB : St := .seq (EQT 40 (RA 11 36) (.v 35)) (.asg 41 (.add (.v 41) (.mul (.v 40) (RA 24 36))))
def NONEMP : St := St.forL 35 (.v 21) (St.ifEq (RA 5 35) (.c 2) .skip
  (St.seqs [.asg 41 (.c 0), St.forL 36 (.v 23) NEB, .ite (.c 1) (.v 41) .skip (.asg 55 (.c 0))]))

def HASB : St := St.seqs [EQT 39 (RA 11 37) (.v 38), EQT 44 (RA 12 37) (RA 12 35),
  .asg 41 (.add (.v 41) (.mul (.mul (.v 39) (.v 44)) (RA 24 37)))]
def HAS : St := St.seqs [.asg 41 (.c 0), St.forL 37 (.v 23) HASB,
  .ite (.c 1) (.v 41) (.asg 40 (.c 1)) (.asg 40 (.c 0))]

def COLB : St := St.seqs [.asg 42 (.c 0),
  St.forL 36 (.v 27) (St.seqs [.asg 38 (RA 14 36), HAS, .asg 42 (.add (.v 42) (.mul (.v 40) (P2 36)))]),
  .asg 43 (.c 0),
  St.forL 36 (.v 28) (St.seqs [.asg 38 (RA 16 36), HAS, .asg 43 (.add (.v 43) (.mul (.v 40) (P2 36)))]),
  WA 26 35 (.v 42), WA 27 35 (.v 43)]
def COLS : St := St.forL 35 (.v 23) COLB

def G0 : St := St.seqs [.asg 40 (.c 1),
  St.forL 39 (.v 27) (.asg 40 (.mul (.v 40) (.sub (.c 1) (.mul (BIT (.v 36) (P2 39))
    (.sub (.c 1) (BIT (.v 57) (P2 39))))))),
  St.forL 39 (.v 27) (St.forL 41 (.v 27) (St.seqs [.asg 42 (RA 14 39), .asg 43 (RA 14 41),
    .asg 44 (.mul (BIT (.v 36) (P2 39)) (BIT (.v 36) (P2 41))),
    .asg 40 (.mul (.v 40) (.sub (.c 1) (.mul (.v 44) (ADJ 42 43))))]))]

def TLB (M : ℕ) : St := St.seqs [.asg 44 (BIT (.v M) (P2 39)), .asg 41 (.c 0), .asg 42 (RA 16 39),
  St.forL 43 (.v 27) (.seq (.asg 63 (RA 14 43))
    (.asg 41 (.add (.v 41) (.mul (BIT (.v 36) (P2 43)) (ADJ 42 63))))),
  .ite (.c 1) (.mul (.v 44) (.v 41)) (.seq (WA 28 59 (.v 39)) (.asg 59 (.add (.v 59) (.c 1)))) .skip]
def TLIST (M : ℕ) : St := .seq (.asg 59 (.c 0)) (St.forL 39 (.v 28) (TLB M))

def TMB (F : ℕ) : St := St.seqs [.asg 41 (RA 28 39), .asg 42 (BIT (.v 37) (P2 39)),
  .asg 44 (BIT (.v F) (P2 41)), .asg 60 (.add (.v 60) (.mul (.mul (.v 42) (.v 44)) (P2 41)))]
def TM (F : ℕ) : St := .seq (.asg 60 (.c 0)) (St.forL 39 (.v 59) (TMB F))

def CELL : Ex := .add (.add (.v 56) (.mul (.v 60) (.v 32))) (.v 36)

def INITX : St := St.seqs [G0, TLIST 58, St.forL 37 (P2 59) (.seq (TM 58) (.wr CELL (.v 40)))]
def ZETAX : St := .seq (.asg 61 (BIT (.v 36) (P2 38)))
  (.ite (.c 1) (.v 61) (.seq (TLIST 58) (St.forL 37 (P2 59) (St.seqs [TM 58, .asg 62 CELL,
    .wr (.v 62) (.add (.rd (.v 62)) (.rd (.sub (.v 62) (P2 38))))]))) .skip)

def BB : Ex := .add (.v 33) (.mul (.add (.mul (.v 53) (.v 16)) (.v 35)) (.v 34))

def TBL : St := St.seqs [.asg 56 BB, .asg 57 (RA 26 35), .asg 58 (RA 27 35),
  St.forL 36 (.v 32) INITX, St.forL 38 (.v 27) (St.forL 36 (.v 32) ZETAX)]
def TABLES : St := St.forL 35 (.v 23) (.ite (.c 1) (RA 13 35) TBL .skip)

def HPB : St := .ite (.c 1) (RA 13 35)
  (St.seqs [.asg 50 (RA 27 35), TM 50, .asg 56 BB, .asg 49 (.mul (.v 49) (.rd CELL))]) .skip
def HTAU : St := St.seqs [.asg 48 (.c 0), St.forL 39 (.v 59) (.asg 48 (.add (.v 48) (BIT (.v 37) (P2 39)))),
  .asg 49 (.c 1), St.forL 35 (.v 23) HPB,
  .asg 51 (.mod (.add (.sub (.v 27) (.v 46)) (.v 48)) (.c 2)),
  .asg 45 (.add (.v 45) (.mul (.sub (.c 1) (.mul (.c 2) (.v 51))) (.v 49)))]
def HX : St := St.seqs [.asg 46 (.c 0), St.forL 39 (.v 27) (.asg 46 (.add (.v 46) (BIT (.v 36) (P2 39)))),
  TLIST 47, St.forL 37 (P2 59) HTAU]
def HSUM : St := St.seqs [.asg 45 (.c 0), .asg 47 (.sub (P2 28) (.c 1)), St.forL 36 (.v 32) HX]

def BODY : St := St.seqs [DEC, PROPER, INR, NONEMP, COLS, TABLES, HSUM,
  .ite (.c 1) (.v 55) (.ite (.c 1) (.v 45) (.asg 31 (.c 1)) .skip) .skip]

def OUT : St := St.seqs [.asg 60 (.c 1), .asg 61 (.v 31), .asg 19 (.c 60)]

def MAIN (Δ' C D : ℕ) : St := St.seqs [PARSE, FIRST, DEG, GIND Δ', DEGS, BEST C D, FINAL, SETUP,
  St.forL 53 (.v 30) BODY, OUT]

end KColoringFaster.ZB

namespace KColoringFaster.ZB
open KColoringFaster.ListBootstrap KColoringFaster.RAM

theorem EV_RA {cx : Cx} {σ : ℕ → ℤ} (hB : Base cx σ) {j r i : ℕ} {z : ℤ} (hr16 : 16 ≤ r)
    (hr : σ r = i) (hb : cx.ar j i < 2 ^ cx.W) (hv : σ (cx.ar j i) = z) : EV cx.W σ (RA j r) z :=
  EV.rd (EV_AR hB (EV.v hr16 hr) hb) (by unfold Cx.ar; have := cx.Z_eq; omega) hv

theorem EV.c1 {W : ℕ} {σ : ℕ → ℤ} (h : 1 < 2 ^ W) : EV W σ (.c 1) 1 :=
  ⟨show (1 : ℤ).natAbs < 2 ^ W by rw [Int.natAbs_one]; exact h, rfl⟩
theorem EV.c0 {W : ℕ} {σ : ℕ → ℤ} : EV W σ (.c 0) 0 :=
  ⟨show (0 : ℤ).natAbs < 2 ^ W by rw [Int.natAbs_zero]; exact Nat.two_pow_pos W, rfl⟩
theorem EV.vN {W : ℕ} {σ : ℕ → ℤ} {r : ℕ} {z : ℤ} (h : σ r = z) (h16 : 16 ≤ r := by norm_num) :
    EV W σ (.v r) z := EV.v h16 h

theorem nabN {z : ℤ} {N B : ℕ} (h0 : 0 ≤ z) (h : z ≤ (B : ℤ)) (hB : B < N) : z.natAbs < N := by
  have := Int.natAbs_of_nonneg h0; omega

theorem nabZ {z : ℤ} {N B : ℕ} (h0 : -(B : ℤ) ≤ z) (h : z ≤ (B : ℤ)) (hB : B < N) : z.natAbs < N := by
  omega

def B01 (z : ℤ) : Prop := z = 0 ∨ z = 1

theorem B01.mul {a b : ℤ} (ha : B01 a) (hb : B01 b) : B01 (a * b) := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [B01]
theorem B01.one_sub {a : ℤ} (ha : B01 a) : B01 (1 - a) := by
  rcases ha with rfl | rfl <;> simp [B01]
theorem B01.nab {W : ℕ} {z : ℤ} (h : B01 z) (hW : 1 < 2 ^ W) : z.natAbs < 2 ^ W := by
  rcases h with rfl | rfl
  · rw [Int.natAbs_zero]; omega
  · rw [Int.natAbs_one]; exact hW
theorem B01.ite (p : Prop) [Decidable p] : B01 (if p then 1 else 0) := by
  unfold B01; split_ifs <;> simp

theorem RA_depth (j r : ℕ) : (RA j r).depth = 3 := by simp [RA, AR, Ex.depth]
theorem ADJ_depth (i j : ℕ) : (ADJ i j).depth = 3 := by simp [ADJ, Ex.depth]

theorem SHT.waV {cx : Cx} {j r : ℕ} {v : Ex} {P Q : (ℕ → ℤ) → Prop} (hdv : v.depth ≤ 15)
    (h : ∀ σ, P σ → Base cx σ ∧ 16 ≤ r ∧ ∃ (i : ℕ) (z : ℤ), σ r = i ∧ cx.ar j i < 2 ^ cx.W ∧
      EV cx.W σ v z ∧ Q (Function.update σ (cx.ar j i) z)) :
    SHT cx.W (WA j r v) P Q ((AR j (.v r)).size + v.size + 1) := by
  apply SHT.wrV (by simp [AR, Ex.depth]) hdv
  intro σ hσ
  obtain ⟨hB, h16, i, z, hr, hb, hv, hQ⟩ := h σ hσ
  exact ⟨cx.ar j i, z, EV_AR hB (EV.v h16 hr) hb, hv, by unfold Cx.ar; have := cx.Z_eq; omega, hQ⟩

theorem forCost_monoN' {N N' S T : ℕ} (h : N ≤ N') : forCost N S T ≤ forCost N' S T := by
  unfold forCost; have := Nat.mul_le_mul_right (T + 4 + (1 + (S + 2)) + 2) h; omega

theorem forCost_monoT {N S T T' : ℕ} (h : T ≤ T') : forCost N S T ≤ forCost N S T' := by
  unfold forCost; have := Nat.mul_le_mul_left N (show T + 4 + (1 + (S + 2)) + 2 ≤ T' + 4 + (1 + (S + 2)) + 2 by omega); omega

def Room (cx : Cx) (C D : ℕ) : Prop := (C + D + 4) * 2 ^ (4 * cx.L ^ 2 + 64 * cx.L + 64) < 2 ^ cx.W

theorem Room.big {cx : Cx} {C D : ℕ} (h : Room cx C D) : 2 ^ (4 * cx.L ^ 2 + 64 * cx.L + 64) < 2 ^ cx.W := by
  unfold Room at h; nlinarith [Nat.one_le_two_pow (n := 4 * cx.L ^ 2 + 64 * cx.L + 64)]

theorem Room.lin {cx : Cx} {C D : ℕ} (h : Room cx C D) : 64 * cx.L + 64 + cx.Z + C + D < 2 ^ cx.W := by
  have h2 : 64 * cx.L + 64 < 2 ^ (64 * cx.L + 64) := Nat.lt_two_pow_self
  have h3 : 2 ^ (64 * cx.L + 64) ≤ 2 ^ (4 * cx.L ^ 2 + 64 * cx.L + 64) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have hZ := cx.Z_eq
  have hp : 1 ≤ 2 ^ (4 * cx.L ^ 2 + 64 * cx.L + 64) := Nat.one_le_two_pow
  unfold Room at h
  generalize 2 ^ (4 * cx.L ^ 2 + 64 * cx.L + 64) = X at *
  nlinarith

theorem Room.roomA {cx : Cx} {C D : ℕ} (h : Room cx C D) : RoomA cx := by
  have := h.lin; unfold RoomA; omega

theorem fold_ht {W i r : ℕ} {hi E : Ex} (N : ℕ) (P : (ℕ → ℤ) → Prop) (acc : ℕ → ℤ)
    (h16i : 16 ≤ i) (h16r : 16 ≤ r) (hir : i ≠ r) (hdi : hi.depth ≤ 14) (hdE : E.depth ≤ 16)
    (hN : N + 2 < 2 ^ W)
    (hPi : ∀ σ (z : ℤ), P σ → P (Function.update σ i z)) (hPr : ∀ σ (z : ℤ), P σ → P (Function.update σ r z))
    (hhi : ∀ σ, P σ → hi.ok W σ ∧ hi.eval σ = N)
    (hE : ∀ j < N, ∀ σ, P σ → σ i = j → σ r = acc j → EV W σ E (acc (j + 1))) :
    SHT W (St.forL i hi (.asg r E)) (fun σ => P σ ∧ σ r = acc 0)
      (fun σ => (P σ ∧ σ r = acc N) ∧ σ i = N) (forCost N hi.size (E.size + 1)) := by
  apply SHT.forL N (fun j σ => P σ ∧ σ r = acc j) h16i hdi hN
  · rintro σ ⟨hP, hr⟩; exact ⟨hPi σ 0 hP, by rw [upd_ne (Ne.symm hir)]; exact hr⟩
  · rintro j σ _ ⟨hP, _⟩; exact hhi σ hP
  · rintro j σ z ⟨hP, hr⟩; exact ⟨hPi σ z hP, by rw [upd_ne (Ne.symm hir)]; exact hr⟩
  · intro j hj
    apply SHT.asgV hdE
    rintro σ ⟨⟨hP, hr⟩, hi'⟩
    exact ⟨h16r, acc (j + 1), hE j hj σ hP hi' hr, ⟨hPr σ _ hP, Function.update_self _ _ _⟩,
      by rw [upd_ne hir]; exact hi'⟩

theorem fill_ht {cx : Cx} {i r j : ℕ} {Hi : Ex} {B : St} (N : ℕ) (Q : (ℕ → ℤ) → Prop) (f : ℕ → ℤ)
    {TB : ℕ} (h16i : 16 ≤ i) (h16r : 16 ≤ r) (hi64 : i < 64) (hdi : Hi.depth ≤ 14)
    (hN : N + 2 < 2 ^ cx.W) (hNL : N ≤ cx.L) (hroom : cx.ar j cx.L < 2 ^ cx.W)
    (hQi : ∀ σ (z : ℤ), Q σ → Q (Function.update σ i z))
    (hQa : ∀ σ (z : ℤ) k, k < N → Q σ → Q (Function.update σ (cx.ar j k) z))
    (hB : ∀ σ, Q σ → Base cx σ) (hHi : ∀ σ, Q σ → Hi.ok cx.W σ ∧ Hi.eval σ = N)
    (hbody : ∀ v < N, SHT cx.W B (fun σ => (Q σ ∧ Arr cx j v f σ) ∧ σ i = v)
      (fun σ => (Q σ ∧ Arr cx j v f σ ∧ σ r = f v) ∧ σ i = v) TB) :
    SHT cx.W (St.forL i Hi (.seq B (WA j i (.v r)))) Q (fun σ => (Q σ ∧ Arr cx j N f σ) ∧ σ i = N)
      (forCost N Hi.size (TB + ((AR j (.v i)).size + 1 + 1))) := by
  have hZ := cx.Z_eq
  apply SHT.forL N (fun v σ => Q σ ∧ Arr cx j v f σ) h16i hdi hN
  · intro σ hQ; exact ⟨hQi σ 0 hQ, fun k hk => absurd hk (by omega)⟩
  · rintro v σ _ ⟨hQ, _⟩; exact hHi σ hQ
  · rintro v σ z ⟨hQ, hA⟩
    exact ⟨hQi σ z hQ, hA.upd (fun k hk => by unfold Cx.ar; omega) _⟩
  · intro v hv
    refine SHT.seq (hbody v hv) ?_
    apply SHT.waV (by simp [Ex.depth])
    rintro σ ⟨⟨hQ, hA, hr⟩, hi'⟩
    refine ⟨hB σ hQ, h16i, v, f v, hi', by unfold Cx.ar at hroom ⊢; omega, EV.v h16r hr,
      ⟨hQa σ _ v hv hQ, hA.snoc rfl⟩, by rw [upd_ne (by unfold Cx.ar; omega)]; exact hi'⟩

theorem foldS_ht {W i r : ℕ} {hi : Ex} {B : St} (N : ℕ) (P : (ℕ → ℤ) → Prop) (acc : ℕ → ℤ) {Tb : ℕ}
    (h16i : 16 ≤ i) (hir : i ≠ r) (hdi : hi.depth ≤ 14) (hN : N + 2 < 2 ^ W)
    (hPi : ∀ σ (z : ℤ), P σ → P (Function.update σ i z))
    (hhi : ∀ σ, P σ → hi.ok W σ ∧ hi.eval σ = N)
    (hB : ∀ j < N, SHT W B (fun σ => (P σ ∧ σ r = acc j) ∧ σ i = j)
      (fun σ => (P σ ∧ σ r = acc (j + 1)) ∧ σ i = j) Tb) :
    SHT W (St.forL i hi B) (fun σ => P σ ∧ σ r = acc 0)
      (fun σ => (P σ ∧ σ r = acc N) ∧ σ i = N) (forCost N hi.size Tb) := by
  apply SHT.forL N (fun j σ => P σ ∧ σ r = acc j) h16i hdi hN
  · rintro σ ⟨hP, hr⟩; exact ⟨hPi σ 0 hP, by rw [upd_ne (Ne.symm hir)]; exact hr⟩
  · rintro j σ _ ⟨hP, _⟩; exact hhi σ hP
  · rintro j σ z ⟨hP, hr⟩; exact ⟨hPi σ z hP, by rw [upd_ne (Ne.symm hir)]; exact hr⟩
  · exact hB

end KColoringFaster.ZB
end

section
open Classical

namespace KColoringFaster.ListBootstrap.ZD

open Finset

variable {n : ℕ} (G : SimpleGraph (Fin n)) (L : Fin n → Finset ℕ)

theorem beta_eq_sum (U : Finset (Fin n)) (j : ℕ) (V T : Finset (Fin n)) :
    beta G L U j V T = ∑ W ∈ V.powerset,
      (if W ⊆ Dset L U j ∧ IndepSet G W ∧ ∀ s ∈ T, (W ∩ nbr G s).Nonempty then 1 else 0) := by
  rw [← card_filter]
  unfold beta
  congr 1
  ext W
  simp only [mem_filter, mem_powerset, subset_inter_iff]
  tauto

theorem Bset_up (U T V W : Finset (Fin n)) (hV : V ∈ Bset G U T) (hVW : V ⊆ W) (hW : W ⊆ U) :
    W ∈ Bset G U T := by
  simp only [Bset, mem_filter, mem_powerset] at hV ⊢
  refine ⟨hW, fun s hs => ?_⟩
  obtain ⟨x, hx⟩ := hV.2 s hs
  exact ⟨x, inter_subset_inter_right hVW hx⟩

theorem beta_int (U : Finset (Fin n)) (j : ℕ) (V T : Finset (Fin n)) :
    (beta G L U j V T : ℤ) = ∑ I ∈ (Dset L U j).powerset,
      (if I ⊆ V ∧ IndepSet G I ∧ ∀ s ∈ T, (I ∩ nbr G s).Nonempty then 1 else 0) := by
  unfold beta
  rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
  rw [← sum_filter, ← sum_filter]
  push_cast
  congr 1
  ext I
  simp only [mem_filter, mem_powerset, subset_inter_iff]
  tauto

theorem sum_sup_sign (U X : Finset (Fin n)) (hX : X ⊆ U) :
    ∑ V ∈ U.powerset, (if X ⊆ V then (-1 : ℤ) ^ (U.card - V.card) else 0) =
      if X = U then 1 else 0 := by
  rw [← sum_filter]
  have e : ∑ V ∈ U.powerset.filter (fun V => X ⊆ V), (-1 : ℤ) ^ (U.card - V.card) =
      ∑ W ∈ (U \ X).powerset, (-1 : ℤ) ^ W.card := by
    apply sum_nbij' (fun V => U \ V) (fun W => U \ W)
    · intro V hV
      simp only [mem_filter, mem_powerset] at hV
      simp only [mem_powerset]
      exact sdiff_subset_sdiff le_rfl hV.2
    · intro W hW
      simp only [mem_powerset] at hW
      simp only [mem_filter, mem_powerset]
      refine ⟨sdiff_subset, fun x hx => ?_⟩
      rw [mem_sdiff]
      exact ⟨hX hx, fun h => (mem_sdiff.mp (hW h)).2 hx⟩
    · intro V hV
      simp only [mem_filter, mem_powerset] at hV
      exact Finset.sdiff_sdiff_eq_self hV.1
    · intro W hW
      simp only [mem_powerset] at hW
      exact Finset.sdiff_sdiff_eq_self (hW.trans sdiff_subset)
    · intro V hV
      simp only [mem_filter, mem_powerset] at hV
      rw [card_sdiff_of_subset hV.1]
  rw [e, sum_powerset_neg_one_pow_card]
  congr 1
  apply propext
  constructor
  · intro h; exact le_antisymm hX (sdiff_eq_empty_iff_subset.mp h)
  · intro h; rw [h, sdiff_self]; rfl

theorem sum_sub_sign (S Gd : Finset (Fin n)) (hG : Gd ⊆ S) :
    ∑ T ∈ S.powerset, (if T ⊆ Gd then (-1 : ℤ) ^ T.card else 0) = if Gd = ∅ then 1 else 0 := by
  rw [← sum_filter]
  have : S.powerset.filter (fun T => T ⊆ Gd) = Gd.powerset := by
    ext T; simp only [mem_filter, mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨h.trans hG, h⟩⟩
  rw [this, sum_powerset_neg_one_pow_card]

noncomputable def GdS (P : Finset ℕ) (S : Finset (Fin n))
    (f : (j : ℕ) → j ∈ P → Finset (Fin n)) : Finset (Fin n) :=
  S.filter fun s => ∀ x ∈ P.attach, x.1 ∈ L s → (f x.1 x.2 ∩ nbr G s).Nonempty

theorem hvalP_count (P : Finset ℕ) (A S T : Finset (Fin n)) :
    hvalP G L P A S T = ∑ f ∈ P.pi (fun j => (Dset L (A \ S) j).powerset),
      (if P.attach.biUnion (fun x => f x.1 x.2) = A \ S ∧
          ∀ x ∈ P.attach, IndepSet G (f x.1 x.2) ∧
            ∀ s ∈ T ∩ Sj L S x.1, (f x.1 x.2 ∩ nbr G s).Nonempty then 1 else 0) := by
  unfold hvalP
  set U := A \ S
  simp_rw [beta_int, prod_sum, prod_boole, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro f hf
  rw [mem_pi] at hf
  have hXU : P.attach.biUnion (fun x => f x.1 x.2) ⊆ U := by
    refine biUnion_subset.mpr fun x _ => ?_
    exact (mem_powerset.mp (hf x.1 x.2)).trans (filter_subset _ _)
  rw [Finset.sum_congr rfl (g := fun V => (if ∀ x ∈ P.attach, IndepSet G (f x.1 x.2) ∧
        ∀ s ∈ T ∩ Sj L S x.1, (f x.1 x.2 ∩ nbr G s).Nonempty then (1 : ℤ) else 0) *
      (if P.attach.biUnion (fun x => f x.1 x.2) ⊆ V then (-1 : ℤ) ^ (U.card - V.card) else 0)) ?hkey]
  swap
  · intro V _
    by_cases h1 : ∀ x ∈ P.attach, IndepSet G (f x.1 x.2) ∧
        ∀ s ∈ T ∩ Sj L S x.1, (f x.1 x.2 ∩ nbr G s).Nonempty
    · by_cases h2 : ∀ x ∈ P.attach, f x.1 x.2 ⊆ V
      · have h3 : ∀ x ∈ P.attach, f x.1 x.2 ⊆ V ∧ IndepSet G (f x.1 x.2) ∧
            ∀ s ∈ T ∩ Sj L S x.1, (f x.1 x.2 ∩ nbr G s).Nonempty := fun x hx => ⟨h2 x hx, h1 x hx⟩
        rw [if_pos h3, if_pos h1, if_pos (biUnion_subset.mpr h2)]; ring
      · have h3 : ¬ ∀ x ∈ P.attach, f x.1 x.2 ⊆ V ∧ IndepSet G (f x.1 x.2) ∧
            ∀ s ∈ T ∩ Sj L S x.1, (f x.1 x.2 ∩ nbr G s).Nonempty := fun h => h2 fun x hx => (h x hx).1
        have h4 : ¬ P.attach.biUnion (fun x => f x.1 x.2) ⊆ V := fun h => h2 (biUnion_subset.mp h)
        rw [if_neg h3, if_neg h4]; ring
    · have h3 : ¬ ∀ x ∈ P.attach, f x.1 x.2 ⊆ V ∧ IndepSet G (f x.1 x.2) ∧
          ∀ s ∈ T ∩ Sj L S x.1, (f x.1 x.2 ∩ nbr G s).Nonempty := fun h => h1 fun x hx => (h x hx).2
      rw [if_neg h3, if_neg h1]; ring
  rw [← mul_sum, sum_sup_sign U _ hXU]
  by_cases h1 : ∀ x ∈ P.attach, IndepSet G (f x.1 x.2) ∧
      ∀ s ∈ T ∩ Sj L S x.1, (f x.1 x.2 ∩ nbr G s).Nonempty
  · by_cases h2 : P.attach.biUnion (fun x => f x.1 x.2) = U
    · simp [h1, h2]
    · simp [h1, h2]
  · rw [if_neg h1, zero_mul,
      if_neg (show ¬ (P.attach.biUnion (fun x => f x.1 x.2) = U ∧ _) from fun h => h1 h.2)]

theorem HvalP_count (P : Finset ℕ) (A S : Finset (Fin n)) :
    HvalP G L P A S = ∑ f ∈ P.pi (fun j => (Dset L (A \ S) j).powerset),
      (if P.attach.biUnion (fun x => f x.1 x.2) = A \ S ∧
          (∀ x ∈ P.attach, IndepSet G (f x.1 x.2)) ∧ GdS G L P S f = ∅ then 1 else 0) := by
  unfold HvalP
  simp_rw [hvalP_count, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro f _
  have hG : GdS G L P S f ⊆ S := filter_subset _ _
  have key : ∀ T ∈ S.powerset, ((-1 : ℤ) ^ T.card *
      if P.attach.biUnion (fun x => f x.1 x.2) = A \ S ∧
        ∀ x ∈ P.attach, IndepSet G (f x.1 x.2) ∧
          ∀ s ∈ T ∩ Sj L S x.1, (f x.1 x.2 ∩ nbr G s).Nonempty then 1 else 0) =
      (if P.attach.biUnion (fun x => f x.1 x.2) = A \ S ∧
          (∀ x ∈ P.attach, IndepSet G (f x.1 x.2)) then 1 else 0) *
      (if T ⊆ GdS G L P S f then (-1 : ℤ) ^ T.card else 0) := by
    intro T hT
    rw [mem_powerset] at hT
    have hiff : (∀ x ∈ P.attach, ∀ s ∈ T ∩ Sj L S x.1, (f x.1 x.2 ∩ nbr G s).Nonempty) ↔
        T ⊆ GdS G L P S f := by
      constructor
      · intro h s hs
        simp only [GdS, mem_filter]
        refine ⟨hT hs, fun x hx hxs => h x hx s ?_⟩
        simp only [mem_inter, Sj, mem_filter]; exact ⟨hs, hT hs, hxs⟩
      · intro h x hx s hs
        simp only [mem_inter, Sj, mem_filter] at hs
        have := h hs.1
        simp only [GdS, mem_filter] at this
        exact this.2 x hx hs.2.2
    by_cases hc : P.attach.biUnion (fun x => f x.1 x.2) = A \ S ∧
        (∀ x ∈ P.attach, IndepSet G (f x.1 x.2))
    · by_cases hs : T ⊆ GdS G L P S f
      · rw [if_pos ⟨hc.1, fun x hx => ⟨hc.2 x hx, hiff.mpr hs x hx⟩⟩, if_pos hc, if_pos hs]; ring
      · rw [if_neg (fun h => hs (hiff.mp fun x hx => (h.2 x hx).2)), if_neg hs]; ring
    · rw [if_neg (fun h => hc ⟨h.1, fun x hx => (h.2 x hx).1⟩), if_neg hc]; ring
  rw [sum_congr rfl key, ← mul_sum, sum_sub_sign S _ hG]
  by_cases hc : P.attach.biUnion (fun x => f x.1 x.2) = A \ S ∧
      (∀ x ∈ P.attach, IndepSet G (f x.1 x.2))
  · by_cases hg : GdS G L P S f = ∅
    · simp [hc, hg]
    · simp [hc, hg]
  · rw [if_neg hc, zero_mul, if_neg (fun h => hc (And.intro h.1 h.2.1))]

theorem Hval_eq_HvalP (A S : Finset (Fin n)) : Hval G L A S = HvalP G L (palA L A) A S := rfl

theorem Hval_nonneg (A S : Finset (Fin n)) : 0 ≤ Hval G L A S := by
  rw [Hval_eq_HvalP, HvalP_count]
  exact sum_nonneg fun f _ => by split_ifs <;> norm_num

theorem Hval_pos_iff (A S : Finset (Fin n)) (hSA : S ⊆ A) (hind : IndepSet G S)
    (hne : ∀ s ∈ S, (L s).Nonempty) : 0 < Hval G L A S ↔ ColorableOn G L A := by
  rw [Hval_eq_HvalP, HvalP_count]
  set P := palA L A
  set U := A \ S
  have hsymm : ∀ u v, G.Adj u v → G.Adj v u := fun u v h => h.symm
  constructor
  · intro hpos
    obtain ⟨f, hf, hgood⟩ : ∃ f ∈ P.pi (fun j => (Dset L U j).powerset),
        P.attach.biUnion (fun x => f x.1 x.2) = U ∧
          (∀ x ∈ P.attach, IndepSet G (f x.1 x.2)) ∧ GdS G L P S f = ∅ := by
      by_contra hno
      push_neg at hno
      have : ∑ f ∈ P.pi (fun j => (Dset L U j).powerset),
          (if P.attach.biUnion (fun x => f x.1 x.2) = U ∧
            (∀ x ∈ P.attach, IndepSet G (f x.1 x.2)) ∧ GdS G L P S f = ∅ then (1 : ℤ) else 0) = 0 := by
        apply sum_eq_zero; intro f hf
        rw [if_neg]; intro h; exact (Finset.nonempty_iff_ne_empty.mp (hno f hf h.1 h.2.1)) h.2.2
      linarith
    obtain ⟨hcov, hind', hgd⟩ := hgood
    rw [mem_pi] at hf
    have hfD : ∀ x : {x // x ∈ P}, f x.1 x.2 ⊆ Dset L U x.1 := fun x => mem_powerset.mp (hf x.1 x.2)
    let c : Fin n → ℕ := fun u =>
      if h : ∃ x : {x // x ∈ P}, u ∈ f x.1 x.2 then h.choose.1
      else if h' : ∃ x : {x // x ∈ P}, x.1 ∈ L u ∧ ¬ (f x.1 x.2 ∩ nbr G u).Nonempty then h'.choose.1
      else 0
    have hU1 : ∀ u ∈ U, ∃ x : {x // x ∈ P}, u ∈ f x.1 x.2 := by
      intro u hu
      rw [← hcov] at hu
      obtain ⟨x, _, hx⟩ := mem_biUnion.mp hu
      exact ⟨x, hx⟩
    have hS1 : ∀ s ∈ S, ¬ (∃ x : {x // x ∈ P}, s ∈ f x.1 x.2) := by
      rintro s hs ⟨x, hx⟩
      have := (mem_filter.mp (hfD x hx)).1
      exact (mem_sdiff.mp this).2 hs
    have hS2 : ∀ s ∈ S, ∃ x : {x // x ∈ P}, x.1 ∈ L s ∧ ¬ (f x.1 x.2 ∩ nbr G s).Nonempty := by
      intro s hs
      by_contra h
      push_neg at h
      have : s ∈ GdS G L P S f := by
        simp only [GdS, mem_filter]
        exact ⟨hs, fun x _ hx => h x hx⟩
      rw [hgd] at this; simp at this

    have cU : ∀ u ∈ U, ∃ x : {x // x ∈ P}, c u = x.1 ∧ u ∈ f x.1 x.2 := by
      intro u hu
      have h := hU1 u hu
      refine ⟨h.choose, ?_, h.choose_spec⟩
      simp only [c, dif_pos h]
    have cS : ∀ s ∈ S, ∃ x : {x // x ∈ P}, c s = x.1 ∧ x.1 ∈ L s ∧
        ¬ (f x.1 x.2 ∩ nbr G s).Nonempty := by
      intro s hs
      have h := hS2 s hs
      refine ⟨h.choose, ?_, h.choose_spec⟩
      simp only [c, dif_neg (hS1 s hs), dif_pos h]
    have hA : ∀ u ∈ A, u ∈ U ∨ u ∈ S := by
      intro u hu; by_cases h : u ∈ S
      · exact Or.inr h
      · exact Or.inl (mem_sdiff.mpr ⟨hu, h⟩)
    refine ⟨c, fun u hu => ?_, fun u hu v hv huv hc => ?_⟩
    · rcases hA u hu with h | h
      · obtain ⟨x, hx, hm⟩ := cU u h
        rw [hx]; exact (mem_filter.mp (hfD x hm)).2
      · obtain ⟨x, hx, hl, _⟩ := cS u h
        rw [hx]; exact hl
    · rcases hA u hu with h1 | h1 <;> rcases hA v hv with h2 | h2
      · obtain ⟨x, hx, hmx⟩ := cU u h1
        obtain ⟨y, hy, hmy⟩ := cU v h2
        have : x = y := Subtype.ext (by rw [← hx, ← hy, hc])
        subst this
        exact hind' x (mem_attach _ _) u hmx v hmy huv
      · obtain ⟨x, hx, hmx⟩ := cU u h1
        obtain ⟨y, hy, _, hne'⟩ := cS v h2
        have : x = y := Subtype.ext (by rw [← hx, ← hy, hc])
        subst this
        exact hne' ⟨u, mem_inter.mpr ⟨hmx, by simp [nbr, hsymm u v huv]⟩⟩
      · obtain ⟨x, hx, _, hne'⟩ := cS u h1
        obtain ⟨y, hy, hmy⟩ := cU v h2
        have : x = y := Subtype.ext (by rw [← hx, ← hy, hc])
        subst this
        exact hne' ⟨v, mem_inter.mpr ⟨hmy, by simp [nbr, huv]⟩⟩
      · exact hind u h1 v h2 huv
  · rintro ⟨c, hL, hE⟩
    let f : (j : ℕ) → j ∈ P → Finset (Fin n) := fun j _ => U.filter fun u => c u = j
    have hPmem : ∀ u ∈ A, c u ∈ P := fun u hu => mem_biUnion.mpr ⟨u, hu, hL u hu⟩
    have hf : f ∈ P.pi (fun j => (Dset L U j).powerset) := by
      rw [mem_pi]; intro j hj
      rw [mem_powerset]; intro u hu
      simp only [f, mem_filter] at hu
      simp only [Dset, mem_filter]
      refine ⟨hu.1, ?_⟩
      rw [← hu.2]; exact hL u (mem_sdiff.mp hu.1).1
    have hcov : P.attach.biUnion (fun x => f x.1 x.2) = U := by
      ext u; simp only [mem_biUnion, mem_attach, true_and, f, mem_filter]
      constructor
      · rintro ⟨_, h, _⟩; exact h
      · intro hu; exact ⟨⟨c u, hPmem u (mem_sdiff.mp hu).1⟩, hu, rfl⟩
    have hind' : ∀ x ∈ P.attach, IndepSet G (f x.1 x.2) := by
      intro x _ u hu v hv huv
      simp only [f, mem_filter] at hu hv
      exact hE u (mem_sdiff.mp hu.1).1 v (mem_sdiff.mp hv.1).1 huv (hu.2.trans hv.2.symm)
    have hgd : GdS G L P S f = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro s hs hall
      have hsA := hSA hs
      obtain ⟨u, hu⟩ := hall ⟨c s, hPmem s hsA⟩ (mem_attach _ _) (hL s hsA)
      simp only [f, mem_inter, mem_filter, nbr, mem_univ, true_and] at hu
      exact hE s hsA u (mem_sdiff.mp hu.1.1).1 hu.2 hu.1.2.symm
    have hle : (1 : ℤ) ≤ ∑ g ∈ P.pi (fun j => (Dset L U j).powerset),
        (if P.attach.biUnion (fun x => g x.1 x.2) = U ∧
          (∀ x ∈ P.attach, IndepSet G (g x.1 x.2)) ∧ GdS G L P S g = ∅ then (1 : ℤ) else 0) := by
      have := single_le_sum (f := fun g => (if P.attach.biUnion (fun x => g x.1 x.2) = U ∧
          (∀ x ∈ P.attach, IndepSet G (g x.1 x.2)) ∧ GdS G L P S g = ∅ then (1 : ℤ) else 0))
        (fun g _ => by split_ifs <;> norm_num) hf
      simp only [if_pos (show _ ∧ _ ∧ _ from ⟨hcov, hind', hgd⟩)] at this
      exact this
    linarith

theorem hvalP_eq_sumB (P : Finset ℕ) (A S T : Finset (Fin n)) (hP : palA L A ⊆ P) (hSA : S ⊆ A)
    (hne : ∀ s ∈ S, (L s).Nonempty) (hT : T ⊆ S) :
    hvalP G L P A S T = ∑ V ∈ Bset G (A \ S) T, (-1 : ℤ) ^ ((A \ S).card - V.card) *
      ∏ j ∈ P, (beta G L (A \ S) j V (T ∩ Sj L S j) : ℤ) := by
  unfold hvalP
  symm
  apply sum_subset (filter_subset _ _)
  intro V hV hnB
  simp only [Bset, mem_filter, not_and, not_forall] at hnB
  obtain ⟨s, hsT, hs⟩ := hnB hV
  obtain ⟨j, hj⟩ := hne s (hT hsT)
  have hjP : j ∈ P := hP (mem_biUnion.mpr ⟨s, hSA (hT hsT), hj⟩)
  rw [prod_eq_zero hjP, mul_zero]
  have : beta G L (A \ S) j V (T ∩ Sj L S j) = 0 := by
    unfold beta
    rw [card_eq_zero, filter_eq_empty_iff]
    intro I hI hc
    apply hs
    obtain ⟨x, hx⟩ := hc.2 s (mem_inter.mpr ⟨hsT, mem_filter.mpr ⟨hT hsT, hj⟩⟩)
    exact ⟨x, inter_subset_inter_right ((mem_powerset.mp hI).trans inter_subset_left) hx⟩
  rw [this]; simp

theorem hval_eq_sumB (A S T : Finset (Fin n)) (hSA : S ⊆ A) (hne : ∀ s ∈ S, (L s).Nonempty)
    (hT : T ⊆ S) :
    hval G L A S T = ∑ V ∈ Bset G (A \ S) T, (-1 : ℤ) ^ ((A \ S).card - V.card) *
      ∏ j ∈ palA L A, (beta G L (A \ S) j V (T ∩ Sj L S j) : ℤ) :=
  hvalP_eq_sumB G L (palA L A) A S T le_rfl hSA hne hT

theorem HvalP_eq_Hval (P : Finset ℕ) (A S : Finset (Fin n)) (hP : palA L A ⊆ P) (hSA : S ⊆ A) :
    HvalP G L P A S = Hval G L A S := by
  unfold HvalP Hval
  apply sum_congr rfl; intro T _
  congr 1
  unfold hvalP hval
  apply sum_congr rfl; intro V _
  congr 1
  symm
  apply prod_subset hP
  intro j _ hj
  have hD : Dset L (A \ S) j = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro u hu hju
    exact hj (mem_biUnion.mpr ⟨u, (mem_sdiff.mp hu).1, hju⟩)
  have hSj : Sj L S j = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro s hs hjs
    exact hj (mem_biUnion.mpr ⟨s, hSA hs, hjs⟩)
  unfold beta
  rw [hD, hSj, inter_empty, inter_empty, powerset_empty]
  rw [filter_singleton, if_pos ⟨fun u hu => by simp at hu, fun s hs => by simp at hs⟩]
  simp

end KColoringFaster.ListBootstrap.ZD
end

section
open Classical

namespace KColoringFaster.ListBootstrap.ZD

open Finset

variable {n : ℕ} (G : SimpleGraph (Fin n)) (L : Fin n → Finset ℕ)

theorem precolor_iff (I : ListInstance) (V0 : Finset (Fin I.n)) :
    ListColorable I ↔ ∃ c : Fin I.n → ℕ, (∀ z ∈ V0, c z ∈ I.L z) ∧
      (∀ z ∈ V0, ∀ w ∈ V0, I.G.Adj z w → c z ≠ c w) ∧
      ColorableOn I.G (resL I.G I.L V0 c) V0ᶜ := by
  constructor
  · rintro ⟨w, hL, hE⟩
    refine ⟨w, fun z _ => hL z, fun z _ x _ h => hE z x h, w, fun u _ => ?_,
      fun u _ v _ h => hE u v h⟩
    simp only [resL, mem_sdiff, mem_image, mem_filter, not_exists, not_and]
    exact ⟨hL u, fun z ⟨_, hz⟩ hc => hE u z hz hc.symm⟩
  · rintro ⟨c, hcL, hcE, c', hL', hE'⟩
    refine ⟨fun u => if u ∈ V0 then c u else c' u, fun u => ?_, fun u v h => ?_⟩
    · by_cases hu : u ∈ V0
      · simp [hu, hcL u hu]
      · simp only [hu, if_false]
        exact (mem_sdiff.mp (hL' u (by simpa using hu))).1
    · by_cases hu : u ∈ V0 <;> by_cases hv : v ∈ V0
      · simp only [hu, hv, if_true]; exact hcE u hu v hv h
      · simp only [hu, hv, if_true, if_false]
        intro hc
        have := hL' v (by simpa using hv)
        simp only [resL, mem_sdiff, mem_image, mem_filter] at this
        exact this.2 ⟨u, ⟨hu, h.symm⟩, hc⟩
      · simp only [hu, hv, if_true, if_false]
        intro hc
        have := hL' u (by simpa using hu)
        simp only [resL, mem_sdiff, mem_image, mem_filter] at this
        exact this.2 ⟨v, ⟨hv, h⟩, hc.symm⟩
      · simp only [hu, hv, if_false]
        exact hE' u (by simpa using hu) v (by simpa using hv) h

theorem resL_congr (V0 : Finset (Fin n)) (c c' : Fin n → ℕ) (h : ∀ z ∈ V0, c z = c' z) :
    resL G L V0 c = resL G L V0 c' := by
  funext u
  unfold resL
  congr 1
  exact image_congr fun z hz => h z (mem_filter.mp hz).1

theorem colorableOn_diff (A X : Finset (Fin n)) (hXA : X ⊆ A) (hne : ∀ x ∈ X, (L x).Nonempty)
    (hiso : ∀ x ∈ X, ∀ u ∈ A, ¬ G.Adj x u) : ColorableOn G L A ↔ ColorableOn G L (A \ X) := by
  constructor
  · rintro ⟨c, hL, hE⟩
    exact ⟨c, fun u hu => hL u (mem_sdiff.mp hu).1,
      fun u hu v hv h => hE u (mem_sdiff.mp hu).1 v (mem_sdiff.mp hv).1 h⟩
  · rintro ⟨c, hL, hE⟩
    refine ⟨fun u => if hu : u ∈ X then (hne u hu).choose else c u, fun u hu => ?_,
      fun u hu v hv h => ?_⟩
    · by_cases hx : u ∈ X
      · simp only [hx, dif_pos]; exact (hne u hx).choose_spec
      · simp only [hx, dif_neg, not_false_eq_true]; exact hL u (mem_sdiff.mpr ⟨hu, hx⟩)
    · by_cases hx : u ∈ X
      · exact absurd h (hiso u hx v hv)
      by_cases hy : v ∈ X
      · exact absurd h.symm (hiso v hy u hu)
      simp only [hx, hy, dif_neg, not_false_eq_true]
      exact hE u (mem_sdiff.mpr ⟨hu, hx⟩) v (mem_sdiff.mpr ⟨hv, hy⟩) h

theorem gInd_sub (cand : Finset (Fin n)) (m : ℕ) : gInd G cand m ⊆ cand := by
  induction m with
  | zero => simp [gInd]
  | succ m ih =>
    unfold gInd
    split_ifs with h1 h2
    · exact insert_subset h2.1 ih
    · exact ih
    · exact ih

theorem gInd_indep (cand : Finset (Fin n)) (m : ℕ) : IndepSet G (gInd G cand m) := by
  induction m with
  | zero => simp [gInd, IndepSet]
  | succ m ih =>
    unfold gInd
    split_ifs with h1 h2
    · intro u hu v hv
      rw [mem_insert] at hu hv
      rcases hu with rfl | hu <;> rcases hv with rfl | hv
      · exact G.irrefl
      · exact fun h => h2.2 v hv h.symm
      · exact h2.2 u hu
      · exact ih u hu v hv
    · exact ih
    · exact ih

theorem gInd_succ (cand : Finset (Fin n)) (m : ℕ) : gInd G cand (m + 1) =
    if h : m < n then
      (if (⟨m, h⟩ : Fin n) ∈ cand ∧ ∀ u ∈ gInd G cand m, ¬ G.Adj u ⟨m, h⟩ then
        insert ⟨m, h⟩ (gInd G cand m) else gInd G cand m)
    else gInd G cand m := rfl

theorem gInd_mono (cand : Finset (Fin n)) {m m' : ℕ} (h : m ≤ m') :
    gInd G cand m ⊆ gInd G cand m' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    refine ih.trans ?_
    conv_rhs => unfold gInd
    split_ifs
    · exact subset_insert _ _
    · exact le_rfl
    · exact le_rfl

theorem gInd_dom (cand : Finset (Fin n)) (v : Fin n) (hv : v ∈ cand) :
    v ∈ gInd G cand n ∨ ∃ u ∈ gInd G cand n, G.Adj u v := by
  have key : v ∈ gInd G cand (v.val + 1) ∨ ∃ u ∈ gInd G cand v.val, G.Adj u v := by
    rw [gInd_succ, dif_pos v.isLt]
    by_cases h : (⟨v.val, v.isLt⟩ : Fin n) ∈ cand ∧ ∀ u ∈ gInd G cand v.val, ¬ G.Adj u ⟨v.val, v.isLt⟩
    · left; rw [if_pos h]; exact mem_insert_self _ _
    · right
      push_neg at h
      obtain ⟨u, hu, ha⟩ := h hv
      exact ⟨u, hu, ha⟩
  rcases key with h | ⟨u, hu, ha⟩
  · exact Or.inl (gInd_mono G cand v.isLt h)
  · exact Or.inr ⟨u, gInd_mono G cand v.isLt.le hu, ha⟩

theorem gInd_card (cand : Finset (Fin n)) (Δ' : ℕ) (hdeg : ∀ v ∈ cand, (nbr G v).card ≤ Δ') :
    cand.card ≤ (Δ' + 1) * (gInd G cand n).card := by
  set I := gInd G cand n
  have hsub : cand ⊆ I ∪ I.biUnion (nbr G) := by
    intro v hv
    rcases gInd_dom G cand v hv with h | ⟨u, hu, ha⟩
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_biUnion.mpr ⟨u, hu, by simp [nbr, ha]⟩)
  calc cand.card ≤ (I ∪ I.biUnion (nbr G)).card := card_le_card hsub
    _ ≤ I.card + (I.biUnion (nbr G)).card := card_union_le _ _
    _ ≤ I.card + ∑ u ∈ I, (nbr G u).card := by gcongr; exact card_biUnion_le
    _ ≤ I.card + ∑ _u ∈ I, Δ' := by
        gcongr with u hu; exact hdeg u (gInd_sub G cand n hu)
    _ = (Δ' + 1) * I.card := by rw [sum_const, smul_eq_mul]; ring

theorem gDis_sub (S X : Finset (Fin n)) (m : ℕ) : gDis G S X m ⊆ S := by
  induction m with
  | zero => simp [gDis]
  | succ m ih =>
    unfold gDis
    split_ifs with h1 h2
    · exact insert_subset h2.1 ih
    · exact ih
    · exact ih

theorem gDis_disj (S X : Finset (Fin n)) (m : ℕ) :
    ∀ s ∈ gDis G S X m, ∀ t ∈ gDis G S X m, s ≠ t → Disjoint (nbr G s \ X) (nbr G t \ X) := by
  induction m with
  | zero => simp [gDis]
  | succ m ih =>
    unfold gDis
    split_ifs with h1 h2
    · intro s hs t ht hst
      rw [mem_insert] at hs ht
      rcases hs with rfl | hs <;> rcases ht with rfl | ht
      · exact absurd rfl hst
      · exact (h2.2 t ht).symm
      · exact h2.2 s hs
      · exact ih s hs t ht hst
    · exact ih
    · exact ih

theorem V0d_disj (S : Finset (Fin n)) (hind : IndepSet G S) (d : ℕ) : Disjoint (V0d G S d) S := by
  rw [disjoint_left]
  intro u hu huS
  unfold V0d at hu
  rw [mem_filter] at hu
  have h0 : degS G S u = 0 := by
    unfold degS; rw [card_eq_zero]
    exact filter_eq_empty_iff.mpr fun s hs => hind s hs u huS
  have := hu.2; rw [h0] at this; omega

theorem nbr_card_of_degree (v : Fin n) (Δ : ℝ) (h : (G.degree v : ℝ) ≤ Δ) :
    (nbr G v).card ≤ max ⌊Δ⌋₊ 1 := by
  have e : (nbr G v).card = G.degree v := by
    rw [← G.card_neighborFinset_eq_degree]; congr 1; ext u; simp [nbr]
  rw [e]
  exact le_max_of_le_left (Nat.le_floor h)

theorem count_bound (U S : Finset (Fin n)) (Δ' : ℕ)
    (hdisj : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → Disjoint (nbr G s ∩ U) (nbr G t ∩ U))
    (hle : ∀ s ∈ S, (nbr G s ∩ U).card ≤ Δ') :
    (2 : ℝ) ^ (U \ S.biUnion (fun s => nbr G s ∩ U)).card *
        ∏ s ∈ S, ((2 : ℝ) ^ ((nbr G s ∩ U).card + 1) - 1) ≤
      2 ^ U.card * (2 - (1 / 2 : ℝ) ^ Δ') ^ S.card := by
  set N := S.biUnion (fun s => nbr G s ∩ U)
  have hNU : N ⊆ U := biUnion_subset.mpr fun s _ => inter_subset_right
  have hcardN : N.card = ∑ s ∈ S, (nbr G s ∩ U).card :=
    card_biUnion fun s hs t ht hst => hdisj s hs t ht hst
  have hU : U.card = (U \ N).card + ∑ s ∈ S, (nbr G s ∩ U).card := by
    rw [← hcardN, card_sdiff_of_subset hNU]; have := card_le_card hNU; omega
  rw [hU, pow_add, mul_assoc]
  gcongr
  rw [← prod_pow_eq_pow_sum, ← prod_const, ← prod_mul_distrib]
  apply prod_le_prod
  · intro s _
    have : (1 : ℝ) ≤ 2 ^ ((nbr G s ∩ U).card + 1) := one_le_pow₀ (by norm_num)
    linarith
  · intro s hs
    set a := (nbr G s ∩ U).card
    have ha := hle s hs
    have h2 : (0 : ℝ) < 2 ^ a := by positivity
    rw [pow_succ]
    have : (2 : ℝ) ^ a * (1 / 2) ^ Δ' ≤ 1 := by
      rw [show (2 : ℝ) ^ a * (1 / 2) ^ Δ' = (2 : ℝ) ^ a / 2 ^ Δ' by rw [div_pow, one_pow]; ring]
      rw [div_le_one (by positivity)]
      exact pow_le_pow_right₀ (by norm_num) ha
    nlinarith
end KColoringFaster.ListBootstrap.ZD
end

section
open Classical

namespace KColoringFaster.ListBootstrap.ZD

open Finset

variable {n : ℕ} (G : SimpleGraph (Fin n)) (L : Fin n → Finset ℕ)

theorem gDis_succ' (S X : Finset (Fin n)) (m : ℕ) : gDis G S X (m + 1) =
    if h : m < n then
      (if (⟨m, h⟩ : Fin n) ∈ S ∧ ∀ s ∈ gDis G S X m, Disjoint (nbr G s \ X) (nbr G ⟨m, h⟩ \ X) then
        insert ⟨m, h⟩ (gDis G S X m) else gDis G S X m)
    else gDis G S X m := rfl

theorem gDis_mono' (S X : Finset (Fin n)) {m m' : ℕ} (h : m ≤ m') :
    gDis G S X m ⊆ gDis G S X m' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih =>
    refine ih.trans ?_
    rw [gDis_succ']
    split_ifs
    · exact subset_insert _ _
    · exact le_rfl
    · exact le_rfl

theorem gDis_sub' (S X : Finset (Fin n)) (m : ℕ) : gDis G S X m ⊆ S := by
  induction m with
  | zero => simp [gDis]
  | succ m ih =>
    rw [gDis_succ']
    split_ifs with h1 h2
    · exact insert_subset h2.1 ih
    · exact ih
    · exact ih

theorem gDis_dom (S X : Finset (Fin n)) (t : Fin n) (ht : t ∈ S) :
    t ∈ gDis G S X n ∨ ∃ s ∈ gDis G S X n, ¬ Disjoint (nbr G s \ X) (nbr G t \ X) := by
  have key : t ∈ gDis G S X (t.val + 1) ∨
      ∃ s ∈ gDis G S X t.val, ¬ Disjoint (nbr G s \ X) (nbr G t \ X) := by
    rw [gDis_succ', dif_pos t.isLt]
    by_cases h : (⟨t.val, t.isLt⟩ : Fin n) ∈ S ∧
        ∀ s ∈ gDis G S X t.val, Disjoint (nbr G s \ X) (nbr G ⟨t.val, t.isLt⟩ \ X)
    · left; rw [if_pos h]; exact mem_insert_self _ _
    · right
      simp only [not_and, not_forall] at h
      obtain ⟨s, hs, hd⟩ := h ht
      exact ⟨s, hs, hd⟩
  rcases key with h | ⟨s, hs, hd⟩
  · exact Or.inl (gDis_mono' G S X t.isLt h)
  · exact Or.inr ⟨s, gDis_mono' G S X t.isLt.le hs, hd⟩

theorem gDis_card (S : Finset (Fin n)) (Δ' d : ℕ) (hΔ : 1 ≤ Δ') (hd : 1 ≤ d)
    (hdeg : ∀ s ∈ S, (nbr G s).card ≤ Δ') :
    S.card ≤ Δ' * d * (gDis G S (V0d G S d) n).card := by
  set X := V0d G S d
  set F := gDis G S X n
  let K : Fin n → Finset (Fin n) := fun s =>
    insert s (S.filter fun t => ¬ Disjoint (nbr G s \ X) (nbr G t \ X))
  have hcov : S ⊆ F.biUnion K := by
    intro t ht
    rcases gDis_dom G S X t ht with h | ⟨s, hs, hd⟩
    · exact mem_biUnion.mpr ⟨t, h, mem_insert_self _ _⟩
    · exact mem_biUnion.mpr ⟨s, hs, mem_insert_of_mem (mem_filter.mpr ⟨ht, hd⟩)⟩
  have hK : ∀ s ∈ F, (K s).card ≤ Δ' * d := by
    intro s hsF
    have hsS := gDis_sub' G S X n hsF
    by_cases he : (nbr G s \ X) = ∅
    · have : K s = {s} := by
        ext t; simp only [K, mem_insert, mem_filter, mem_singleton, he, disjoint_empty_left,
          not_true_eq_false, and_false, or_false]
      rw [this, card_singleton]; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
    · have hsub : K s ⊆ (nbr G s \ X).biUnion fun u => S.filter fun t => G.Adj t u := by
        intro t ht
        rcases mem_insert.mp ht with rfl | ht
        · obtain ⟨u, hu⟩ := nonempty_iff_ne_empty.mpr he
          refine mem_biUnion.mpr ⟨u, hu, mem_filter.mpr ⟨hsS, ?_⟩⟩
          simpa [nbr] using (mem_sdiff.mp hu).1
        · obtain ⟨htS, hnd⟩ := mem_filter.mp ht
          rw [not_disjoint_iff] at hnd
          obtain ⟨u, hu1, hu2⟩ := hnd
          refine mem_biUnion.mpr ⟨u, hu1, mem_filter.mpr ⟨htS, ?_⟩⟩
          simpa [nbr] using (mem_sdiff.mp hu2).1
      calc (K s).card ≤ ((nbr G s \ X).biUnion fun u => S.filter fun t => G.Adj t u).card :=
            card_le_card hsub
        _ ≤ ∑ u ∈ nbr G s \ X, (S.filter fun t => G.Adj t u).card := card_biUnion_le
        _ ≤ ∑ _u ∈ nbr G s \ X, d := by
            gcongr with u hu
            have hu' := (mem_sdiff.mp hu).2
            simp only [X, V0d, mem_filter, mem_univ, true_and, not_lt] at hu'
            exact hu'
        _ = (nbr G s \ X).card * d := by rw [sum_const, smul_eq_mul]
        _ ≤ Δ' * d := by
            gcongr; exact (card_le_card sdiff_subset).trans (hdeg s hsS)
  calc S.card ≤ (F.biUnion K).card := card_le_card hcov
    _ ≤ ∑ s ∈ F, (K s).card := card_biUnion_le
    _ ≤ ∑ _s ∈ F, Δ' * d := sum_le_sum hK
    _ = Δ' * d * F.card := by rw [sum_const, smul_eq_mul, mul_comm]

theorem sum_V0d_le (S : Finset (Fin n)) (Δ' D : ℕ) (hdeg : ∀ s ∈ S, (nbr G s).card ≤ Δ') :
    ∑ d ∈ Icc 1 D, (V0d G S d).card ≤ Δ' * S.card := by
  have e1 : ∀ d, (V0d G S d).card = ∑ u : Fin n, if d < degS G S u then 1 else 0 := by
    intro d; unfold V0d; rw [card_filter]
  simp_rw [e1]
  rw [sum_comm]
  calc ∑ u : Fin n, ∑ d ∈ Icc 1 D, (if d < degS G S u then 1 else 0)
      ≤ ∑ u : Fin n, degS G S u := by
        gcongr with u
        rw [← card_filter]
        calc ((Icc 1 D).filter fun d => d < degS G S u).card ≤ (Ico 1 (degS G S u)).card := by
              apply card_le_card; intro d hd
              simp only [mem_filter, mem_Icc] at hd; simp only [mem_Ico]; omega
          _ ≤ degS G S u := by simp
    _ = ∑ s ∈ S, (nbr G s).card := by
        unfold degS
        simp_rw [card_filter]
        rw [sum_comm]
        apply sum_congr rfl; intro s _
        rw [← card_filter]; congr 1
    _ ≤ ∑ _s ∈ S, Δ' := sum_le_sum hdeg
    _ = Δ' * S.card := by rw [sum_const, smul_eq_mul, mul_comm]

theorem harmonic_four_pow (m : ℕ) : (m : ℝ) ≤ ∑ d ∈ Icc 1 (4 ^ m), ((d : ℕ) : ℝ)⁻¹ := by
  have h1 := log_add_one_le_harmonic (4 ^ m)
  rw [harmonic_eq_sum_Icc] at h1
  push_cast at h1
  have h2 : (m : ℝ) ≤ Real.log ((4 : ℝ) ^ m + 1) := by
    have hl4 : (1 : ℝ) ≤ Real.log 4 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have := Real.exp_one_lt_d9; linarith
    calc (m : ℝ) ≤ m * Real.log 4 := le_mul_of_one_le_right (by positivity) hl4
      _ = Real.log ((4 : ℝ) ^ m) := by rw [Real.log_pow]
      _ ≤ Real.log ((4 : ℝ) ^ m + 1) :=
          Real.log_le_log (by positivity) (by linarith)
  linarith

theorem removal (S : Finset (Fin n)) (Δ' C : ℕ) (hΔ : 1 ≤ Δ')
    (hdeg : ∀ s ∈ S, (nbr G s).card ≤ Δ') :
    ∃ d, 1 ≤ d ∧ d ≤ Dval Δ' C ∧ (S.card : ℝ) / Dval Δ' C ≤ (score G S C d : ℝ) := by
  set D := Dval Δ' C
  set m := Δ' * (C * Δ' + 1)
  have hD : D = 4 ^ m := rfl
  have hDpos : 0 < D := by rw [hD]; positivity
  have hne : (Icc 1 D).Nonempty := ⟨1, by simp; omega⟩
  have hsum : ∑ _d ∈ Icc 1 D, ((S.card : ℝ) / D) ≤ ∑ d ∈ Icc 1 D, (score G S C d : ℝ) := by
    rw [sum_const, Nat.card_Icc, nsmul_eq_mul, show D + 1 - 1 = D by omega]
    rw [mul_div_cancel₀ _ (by positivity)]
    have hΔr : (0 : ℝ) < Δ' := by exact_mod_cast hΔ
    have hlow : ∀ d ∈ Icc 1 D, (S.card : ℝ) / Δ' * ((d : ℕ) : ℝ)⁻¹ - C * (V0d G S d).card ≤
        (score G S C d : ℝ) := by
      intro d hd
      have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
      have hg := gDis_card G S Δ' d hΔ hd1 hdeg
      unfold score; push_cast
      have hdr : (0 : ℝ) < d := by exact_mod_cast hd1
      have : (S.card : ℝ) / Δ' * (d : ℝ)⁻¹ ≤ (gDis G S (V0d G S d) n).card := by
        have e : (S.card : ℝ) / Δ' * (d : ℝ)⁻¹ = S.card / (Δ' * d) := by field_simp
        rw [e, div_le_iff₀ (by positivity)]
        have : ((S.card : ℕ) : ℝ) ≤ ((Δ' * d * (gDis G S (V0d G S d) n).card : ℕ) : ℝ) := by
          exact_mod_cast hg
        push_cast at this; linarith
      linarith
    have hH := harmonic_four_pow m
    have hV := sum_V0d_le G S Δ' D hdeg
    have hVr : (∑ d ∈ Icc 1 D, ((V0d G S d).card : ℝ)) ≤ Δ' * S.card := by exact_mod_cast hV
    calc (S.card : ℝ) = (S.card : ℝ) / Δ' * m - C * (Δ' * S.card) := by
          simp only [m]; push_cast; field_simp; ring
      _ ≤ (S.card : ℝ) / Δ' * ∑ d ∈ Icc 1 D, ((d : ℕ) : ℝ)⁻¹ -
            C * ∑ d ∈ Icc 1 D, ((V0d G S d).card : ℝ) := by
          rw [← hD] at hH
          gcongr
      _ = ∑ d ∈ Icc 1 D, ((S.card : ℝ) / Δ' * ((d : ℕ) : ℝ)⁻¹ - C * (V0d G S d).card) := by
          rw [sum_sub_distrib, mul_sum, mul_sum]
      _ ≤ ∑ d ∈ Icc 1 D, (score G S C d : ℝ) := sum_le_sum hlow
  obtain ⟨d, hd, hle⟩ := exists_le_of_sum_le hne hsum
  exact ⟨d, (mem_Icc.mp hd).1, (mem_Icc.mp hd).2, hle⟩

theorem exists_C (k Δ' : ℕ) : ∃ C : ℕ, (k : ℝ) * (1 - (1 / 2 : ℝ) ^ (Δ' + 1)) ^ C ≤ 1 := by
  have hp : (0 : ℝ) < (1 / 2) ^ (Δ' + 1) := by positivity
  have hp1 : (1 / 2 : ℝ) ^ (Δ' + 1) ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ (Δ' + 1) ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 2 := by norm_num
  obtain ⟨C, hC⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity)
    (show 1 - (1 / 2 : ℝ) ^ (Δ' + 1) < 1 by linarith)
  refine ⟨C, ?_⟩
  have hq : 0 ≤ (1 - (1 / 2 : ℝ) ^ (Δ' + 1)) ^ C := pow_nonneg (by linarith) _
  have hk : (0 : ℝ) ≤ k := by positivity
  calc (k : ℝ) * (1 - (1 / 2 : ℝ) ^ (Δ' + 1)) ^ C ≤ k * (1 / ((k : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hC.le hk
    _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith

theorem base_lt_two (Δ' C : ℕ) (α : ℝ) (hα : 0 < α) :
    2 * (1 - (1 / 2 : ℝ) ^ (Δ' + 1)) ^ (α / ((Δ' + 1) * Dval Δ' C)) < 2 := by
  have hp : (0 : ℝ) < (1 / 2) ^ (Δ' + 1) := by positivity
  have hp1 : (1 / 2 : ℝ) ^ (Δ' + 1) ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ (Δ' + 1) ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 2 := by norm_num
  have hD : (0 : ℝ) < Dval Δ' C := by unfold Dval; positivity
  have : (1 - (1 / 2 : ℝ) ^ (Δ' + 1)) ^ (α / ((Δ' + 1) * Dval Δ' C)) < 1 :=
    Real.rpow_lt_one (by linarith) (by linarith) (by positivity)
  linarith

theorem cost_arith (k Δ' C n v0 i sp s : ℕ) (α : ℝ) (hk : 1 ≤ k) (hΔ : 1 ≤ Δ')
    (hC : (k : ℝ) * (1 - (1 / 2 : ℝ) ^ (Δ' + 1)) ^ C ≤ 1) (hsum : v0 + i + sp ≤ n)
    (hscore : (s : ℝ) / Dval Δ' C ≤ ((i + sp : ℕ) : ℝ) - C * v0)
    (hα : α * n ≤ (Δ' + 1) * s) (hα0 : 0 ≤ α) :
    (k : ℝ) ^ v0 * 2 ^ (n - v0 - i - sp) * (2 - (1 / 2 : ℝ) ^ Δ') ^ sp ≤
      (2 * (1 - (1 / 2 : ℝ) ^ (Δ' + 1)) ^ (α / ((Δ' + 1) * Dval Δ' C))) ^ n := by
  set q : ℝ := 1 - (1 / 2 : ℝ) ^ (Δ' + 1) with hqdef
  have hp1 : (1 / 2 : ℝ) ^ (Δ' + 1) ≤ 1 / 2 := by
    calc (1 / 2 : ℝ) ^ (Δ' + 1) ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = 1 / 2 := by norm_num
  have hp0 : (0 : ℝ) < (1 / 2) ^ (Δ' + 1) := by positivity
  have hqh : 1 / 2 ≤ q := by rw [hqdef]; linarith
  have hq0 : 0 < q := by linarith
  have hq1 : q ≤ 1 := by rw [hqdef]; linarith
  have h2q : (2 : ℝ) - (1 / 2) ^ Δ' = 2 * q := by rw [hqdef, pow_succ]; ring
  set D := Dval Δ' C
  have hD : (0 : ℝ) < D := by simp only [D, Dval]; positivity
  set e : ℝ := α / ((Δ' + 1) * D)
  set x : ℝ := ((i + sp : ℕ) : ℝ) - C * v0
  have hex : e * n ≤ x := by
    have : e * n ≤ s / D := by
      simp only [e]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hD]
      have : α * n * D ≤ (Δ' + 1) * s * D := mul_le_mul_of_nonneg_right hα hD.le
      nlinarith
    linarith

  have hR : (2 : ℝ) ^ n * q ^ x ≤ (2 * q ^ e) ^ n := by
    rw [mul_pow, ← Real.rpow_natCast (q ^ e), ← Real.rpow_mul hq0.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hq0 hq1 hex) (by positivity)
  refine le_trans ?_ hR

  have hx : q ^ x = q ^ (i + sp) / (q ^ C) ^ v0 := by
    simp only [x]
    rw [Real.rpow_sub hq0, Real.rpow_natCast, ← pow_mul,
      show (C : ℝ) * v0 = ((C * v0 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  rw [hx, h2q, mul_pow]
  have hqC : 0 < (q ^ C) ^ v0 := by positivity
  rw [mul_div_assoc', le_div_iff₀ hqC]
  have hkq : (k : ℝ) ^ v0 * (q ^ C) ^ v0 ≤ 1 := by
    rw [← mul_pow]; exact pow_le_one₀ (by positivity) hC

  have h2 : (2 : ℝ) ^ (n - v0 - i - sp) * 2 ^ sp * 2 ^ i ≤ 2 ^ n := by
    rw [← pow_add, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h3 : (1 : ℝ) ≤ 2 ^ i * q ^ i := by
    rw [← mul_pow]; exact one_le_pow₀ (by linarith)
  have hA : (0 : ℝ) ≤ 2 ^ (n - v0 - i - sp) * 2 ^ sp := by positivity
  have hB : (0 : ℝ) ≤ q ^ sp := by positivity
  calc (k : ℝ) ^ v0 * 2 ^ (n - v0 - i - sp) * (2 ^ sp * q ^ sp) * (q ^ C) ^ v0
      = ((k : ℝ) ^ v0 * (q ^ C) ^ v0) * (2 ^ (n - v0 - i - sp) * 2 ^ sp) * q ^ sp := by ring
    _ ≤ 1 * (2 ^ (n - v0 - i - sp) * 2 ^ sp) * q ^ sp := by gcongr
    _ ≤ (2 ^ (n - v0 - i - sp) * 2 ^ sp) * (2 ^ i * q ^ i) * q ^ sp := by
        rw [one_mul]; apply mul_le_mul_of_nonneg_right _ hB; exact le_mul_of_one_le_right hA h3
    _ = ((2 ^ (n - v0 - i - sp) * 2 ^ sp * 2 ^ i)) * (q ^ i * q ^ sp) := by ring
    _ ≤ 2 ^ n * (q ^ i * q ^ sp) := by gcongr
    _ = 2 ^ n * q ^ (i + sp) := by rw [pow_add]
end KColoringFaster.ListBootstrap.ZD
end

section

end

section
open Classical

namespace KColoringFaster.ZB
open Finset KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.ZD KColoringFaster.IE
  KColoringFaster.TB

theorem bits_eq (x : ℕ) : bits x = x.bitIndices.toFinset := by
  ext i; simp [mem_bits]

theorem sum_bits_range {β : Type*} [AddCommMonoid β] (k : ℕ) (F : Finset ℕ → β) :
    ∑ x ∈ range (2 ^ k), F (bits x) = ∑ B ∈ (range k).powerset, F B := by
  apply Finset.sum_nbij' (fun x => bits x) (fun B => ∑ i ∈ B, 2 ^ i)
  · intro x hx; simp only [mem_range, mem_powerset, mem_product] at hx ⊢; exact bits_subset_range hx
  · intro B hB; simp only [mem_range, mem_powerset, mem_product] at hB ⊢
    exact Nat.geomSum_lt le_rfl (fun i hi => by simpa using hB hi)
  · intro x _; simp [bits_eq]
  · intro B _; simp [bits_eq]
  · intro x _; rfl

variable {n : ℕ}

noncomputable def UN (U : Finset (Fin n)) : Finset ℕ := U.map Fin.valEmbedding

noncomputable def rk (U : Finset (Fin n)) (v : Fin n) : ℕ := posIn (UN U) v.val

noncomputable def loc (U : Finset (Fin n)) (B : Finset ℕ) : Finset (Fin n) :=
  U.filter fun v => rk U v ∈ B

theorem card_UN (U : Finset (Fin n)) : (UN U).card = U.card := card_map _

theorem mem_UN {U : Finset (Fin n)} {v : Fin n} : v.val ∈ UN U ↔ v ∈ U := by
  simp [UN, Fin.val_inj]

theorem rk_lt {U : Finset (Fin n)} {v : Fin n} (hv : v ∈ U) : rk U v < U.card := by
  rw [← card_UN]; exact posIn_lt (mem_UN.2 hv)

theorem rk_inj {U : Finset (Fin n)} {u v : Fin n} (hu : u ∈ U) (hv : v ∈ U) (h : rk U u = rk U v) :
    u = v := Fin.ext (posIn_inj (mem_UN.2 hu) (mem_UN.2 hv) h)

theorem rk_surj {U : Finset (Fin n)} {i : ℕ} (hi : i < U.card) : ∃ v ∈ U, rk U v = i := by
  rw [← card_UN] at hi
  obtain ⟨w, hw, hwi⟩ := posIn_surj hi
  simp only [UN, mem_map, Fin.valEmbedding_apply] at hw
  obtain ⟨v, hv, rfl⟩ := hw
  exact ⟨v, hv, hwi⟩

theorem rk_mono {U : Finset (Fin n)} {u v : Fin n} (hu : u ∈ U) (h : u < v) : rk U u < rk U v :=
  posIn_strict (mem_UN.2 hu) h

theorem loc_sub (U : Finset (Fin n)) (B : Finset ℕ) : loc U B ⊆ U := filter_subset _ _

theorem image_loc {U : Finset (Fin n)} {B : Finset ℕ} (hB : B ⊆ range U.card) :
    (loc U B).image (rk U) = B := by
  ext i; simp only [mem_image, loc, mem_filter]
  constructor
  · rintro ⟨v, ⟨_, h⟩, rfl⟩; exact h
  · intro hi
    obtain ⟨v, hv, rfl⟩ := rk_surj (by simpa using hB hi)
    exact ⟨v, ⟨hv, hi⟩, rfl⟩

theorem loc_image {U V : Finset (Fin n)} (hV : V ⊆ U) : loc U (V.image (rk U)) = V := by
  ext v; simp only [loc, mem_filter, mem_image]
  constructor
  · rintro ⟨hv, w, hw, e⟩; rwa [← rk_inj (hV hw) hv e]
  · intro h; exact ⟨hV h, v, h, rfl⟩

theorem image_rk_sub {U V : Finset (Fin n)} (hV : V ⊆ U) : V.image (rk U) ⊆ range U.card := by
  intro i hi; simp only [mem_image] at hi; obtain ⟨v, hv, rfl⟩ := hi
  exact mem_range.2 (rk_lt (hV hv))

theorem card_loc {U : Finset (Fin n)} {B : Finset ℕ} (hB : B ⊆ range U.card) :
    (loc U B).card = B.card := by
  conv_rhs => rw [← image_loc hB]
  rw [card_image_of_injOn]
  intro u hu v hv h; exact rk_inj (loc_sub U B hu) (loc_sub U B hv) h

theorem loc_mono {U : Finset (Fin n)} {B B' : Finset ℕ} (h : B ⊆ B') : loc U B ⊆ loc U B' :=
  fun v hv => by simp only [loc, mem_filter] at hv ⊢; exact ⟨hv.1, h hv.2⟩

theorem loc_union (U : Finset (Fin n)) (B B' : Finset ℕ) : loc U (B ∪ B') = loc U B ∪ loc U B' := by
  ext v; simp [loc, and_or_left]

theorem sum_loc {β : Type*} [AddCommMonoid β] (U : Finset (Fin n)) (F : Finset (Fin n) → β) :
    ∑ x ∈ range (2 ^ U.card), F (loc U (bits x)) = ∑ V ∈ U.powerset, F V := by
  rw [sum_bits_range U.card (fun B => F (loc U B))]
  apply Finset.sum_nbij' (fun B => loc U B) (fun V => V.image (rk U))
  · intro B _; simp only [mem_range, mem_powerset, mem_product]
    exact loc_sub U B
  · intro V hV; simp only [mem_range, mem_powerset, mem_product] at hV ⊢
    exact image_rk_sub hV
  · intro B hB; simp only [mem_range, mem_powerset, mem_product] at hB
    exact image_loc hB
  · intro V hV; simp only [mem_range, mem_powerset, mem_product] at hV
    exact loc_image hV
  · intro _ _; rfl

noncomputable def msk (U V : Finset (Fin n)) : ℕ := ∑ v ∈ V, 2 ^ rk U v

theorem msk_eq {U V : Finset (Fin n)} (hV : V ⊆ U) : msk U V = ∑ i ∈ V.image (rk U), 2 ^ i := by
  unfold msk; rw [sum_image]; intro u hu v hv h; exact rk_inj (hV hu) (hV hv) h

theorem bits_msk {U V : Finset (Fin n)} (hV : V ⊆ U) : bits (msk U V) = V.image (rk U) := by
  rw [msk_eq hV, bits_eq]; simp

theorem loc_bits_msk {U V : Finset (Fin n)} (hV : V ⊆ U) : loc U (bits (msk U V)) = V := by
  rw [bits_msk hV, loc_image hV]

theorem msk_lt {U V : Finset (Fin n)} (hV : V ⊆ U) : msk U V < 2 ^ U.card := by
  rw [msk_eq hV]; exact Nat.geomSum_lt le_rfl (fun i hi => mem_range.1 (image_rk_sub hV hi))

theorem msk_inj {U V V' : Finset (Fin n)} (hV : V ⊆ U) (hV' : V' ⊆ U) (h : msk U V = msk U V') :
    V = V' := by
  rw [← loc_bits_msk hV, ← loc_bits_msk hV', h]

theorem msk_loc_bits {U : Finset (Fin n)} {x : ℕ} (hx : x < 2 ^ U.card) : msk U (loc U (bits x)) = x := by
  rw [msk_eq (loc_sub _ _), image_loc (bits_subset_range hx), bits_eq]; simp

variable (G : SimpleGraph (Fin n)) (L : Fin n → Finset ℕ)

noncomputable def TS (S V : Finset (Fin n)) : Finset (Fin n) := S.filter fun s => (V ∩ nbr G s).Nonempty

noncomputable def Hsw (P : Finset ℕ) (A S : Finset (Fin n)) : ℤ :=
  ∑ V ∈ (A \ S).powerset, (-1 : ℤ) ^ ((A \ S).card - V.card) *
    ∑ T ∈ (TS G S V).powerset, (-1 : ℤ) ^ T.card *
      ∏ j ∈ P, (beta G L (A \ S) j V (T ∩ Sj L S j) : ℤ)

theorem HvalP_eq_Hsw (P : Finset ℕ) (A S : Finset (Fin n)) (hP : palA L A ⊆ P) (hSA : S ⊆ A)
    (hne : ∀ s ∈ S, (L s).Nonempty) : HvalP G L P A S = Hsw G L P A S := by
  unfold HvalP Hsw
  rw [sum_congr rfl fun T hT => by rw [hvalP_eq_sumB G L P A S T hP hSA hne (mem_powerset.1 hT)]]
  simp_rw [mul_sum]
  rw [sum_comm' (t' := (A \ S).powerset) (s' := fun V => (TS G S V).powerset)]
  · apply sum_congr rfl; intro V _; apply sum_congr rfl; intro T _; ring
  · intro T V
    simp only [mem_powerset, Bset, mem_filter, TS]
    constructor
    · rintro ⟨hT, hV, hm⟩; exact ⟨fun s hs => mem_filter.2 ⟨hT hs, hm s hs⟩, hV⟩
    · rintro ⟨hT, hV⟩
      exact ⟨fun s hs => (mem_filter.1 (hT hs)).1, hV, fun s hs => (mem_filter.1 (hT hs)).2⟩

variable (U D T : Finset (Fin n))

noncomputable def gz (Y : Finset ℕ) : ℤ :=
  if loc U Y ∈ Bset G U T ∧ loc U Y ⊆ D ∧ IndepSet G (loc U Y) then 1 else 0

noncomputable def Zk (k : ℕ) (X : Finset ℕ) : ℤ :=
  ∑ Y ∈ (X ∩ range k).powerset, gz G U D T (Y ∪ (X \ range k))

theorem Zk_zero (X : Finset ℕ) : Zk G U D T 0 X = gz G U D T X := by
  simp [Zk]

theorem Zk_succ_mem (k : ℕ) (X : Finset ℕ) (hk : k ∈ X) :
    Zk G U D T (k + 1) X = Zk G U D T k X + Zk G U D T k (X.erase k) := by
  unfold Zk
  have e1 : X ∩ range (k + 1) = insert k (X ∩ range k) := by
    ext i; simp only [mem_inter, mem_range, mem_insert]; constructor
    · rintro ⟨h1, h2⟩; rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h | h
      · exact Or.inr ⟨h1, h⟩
      · exact Or.inl h
    · rintro (rfl | ⟨h1, h2⟩); exact ⟨hk, by omega⟩; exact ⟨h1, by omega⟩
  have e2 : (X.erase k) ∩ range k = X ∩ range k := by
    ext i; simp only [mem_inter, mem_erase, mem_range]; constructor
    · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨by omega, h1⟩, h2⟩
  have e3 : (X.erase k) \ range k = X \ range (k + 1) := by
    ext i; simp only [mem_sdiff, mem_erase, mem_range]; constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h2, by omega⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨by omega, h1⟩, by omega⟩
  have e4 : X \ range k = insert k (X \ range (k + 1)) := by
    ext i; simp only [mem_sdiff, mem_range, mem_insert]; constructor
    · rintro ⟨h1, h2⟩; by_cases h : i = k; exact Or.inl h; exact Or.inr ⟨h1, by omega⟩
    · rintro (rfl | ⟨h1, h2⟩); exact ⟨hk, by omega⟩; exact ⟨h1, by omega⟩
  have hk' : k ∉ X ∩ range k := by simp
  rw [e1, sum_powerset_insert hk', e2, e3, e4, add_comm]
  congr 1 <;> apply sum_congr rfl <;> intro Y _ <;> congr 1 <;> ext i <;> simp <;> tauto

theorem Zk_succ_not_mem (k : ℕ) (X : Finset ℕ) (hk : k ∉ X) :
    Zk G U D T (k + 1) X = Zk G U D T k X := by
  unfold Zk
  have e1 : X ∩ range (k + 1) = X ∩ range k := by
    ext i; simp only [mem_inter, mem_range]; constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h | h; exact h; exact absurd (h ▸ h1) hk⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
  have e2 : X \ range (k + 1) = X \ range k := by
    ext i; simp only [mem_sdiff, mem_range]; constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩; refine ⟨h1, fun h => ?_⟩
      exact hk (by rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h; omega; exact h ▸ h1)
  rw [e1, e2]

theorem Zk_eq_zero (k : ℕ) (X : Finset ℕ) (hX : loc U X ∉ Bset G U T) : Zk G U D T k X = 0 := by
  unfold Zk
  apply sum_eq_zero; intro Y hY
  unfold gz; rw [if_neg]; rintro ⟨hB, _⟩
  apply hX
  refine Bset_up G U T _ _ hB (loc_mono ?_) (loc_sub _ _)
  intro i hi; simp only [mem_union, mem_sdiff] at hi
  rcases hi with hi | ⟨hi, _⟩
  · exact (mem_inter.1 (mem_powerset.1 hY hi)).1
  · exact hi

theorem Zk_final (j : ℕ) (X : Finset ℕ) (hX : X ⊆ range U.card) :
    Zk G U (Dset L U j) T U.card X = (beta G L U j (loc U X) T : ℤ) := by
  unfold Zk
  have e1 : X ∩ range U.card = X := inter_eq_left.2 hX
  have e2 : X \ range U.card = ∅ := sdiff_eq_empty_iff_subset.2 hX
  rw [e1, e2, beta_eq_sum]; push_cast
  simp only [union_empty]
  apply sum_nbij' (fun Y => loc U Y) (fun W => W.image (rk U))
  · intro Y hY; simp only [mem_range, mem_powerset, mem_product] at hY ⊢
    exact loc_mono hY
  · intro W hW; simp only [mem_range, mem_powerset, mem_product] at hW ⊢
    rw [← image_loc hX]; exact image_subset_image hW
  · intro Y hY; simp only [mem_range, mem_powerset, mem_product] at hY
    exact image_loc (hY.trans hX)
  · intro W hW; simp only [mem_range, mem_powerset, mem_product] at hW
    exact loc_image (hW.trans (loc_sub _ _))
  · intro Y hY; simp only [mem_powerset] at hY
    unfold gz
    have hsub : loc U Y ⊆ U := loc_sub _ _
    simp only [Bset, mem_filter, mem_powerset]
    by_cases h1 : loc U Y ⊆ Dset L U j ∧ IndepSet G (loc U Y) ∧ ∀ s ∈ T, (loc U Y ∩ nbr G s).Nonempty
    · rw [if_pos ⟨⟨hsub, h1.2.2⟩, h1.1, h1.2.1⟩, if_pos h1]
    · rw [if_neg (fun h => h1 ⟨h.2.1, h.2.2, h.1.2⟩), if_neg h1]

theorem sum_powerset_split {β : Type*} [AddCommMonoid β] (U N : Finset (Fin n))
    (F : Finset (Fin n) → β) :
    ∑ V ∈ U.powerset, F V = ∑ V1 ∈ (U \ N).powerset, ∑ V2 ∈ (U ∩ N).powerset, F (V1 ∪ V2) := by
  rw [← sum_product']
  apply sum_nbij' (fun V => (V \ N, V ∩ N)) (fun p => p.1 ∪ p.2)
  · intro V hV; simp only [mem_range, mem_powerset, mem_product] at hV ⊢
    exact ⟨sdiff_subset_sdiff hV le_rfl, inter_subset_inter_right hV⟩
  · intro p hp; simp only [mem_range, mem_powerset, mem_product] at hp ⊢
    exact union_subset (hp.1.trans sdiff_subset) (hp.2.trans inter_subset_left)
  · intro V _; ext v; simp only [mem_union, mem_sdiff, mem_inter]; tauto
  · intro p hp; simp only [mem_range, mem_powerset, mem_product] at hp
    ext v
    · simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨h | h, hv⟩; exact h; exact absurd ((mem_inter.1 (hp.2 h)).2) hv
      · intro h; exact ⟨Or.inl h, (mem_sdiff.1 (hp.1 h)).2⟩
    · simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨h | h, hv⟩; exact absurd hv (mem_sdiff.1 (hp.1 h)).2; exact h
      · intro h; exact ⟨Or.inr h, (mem_inter.1 (hp.2 h)).2⟩
  · intro V _; simp [sdiff_union_inter]

theorem sum_two_pow_TS (Δ' : ℕ) (S : Finset (Fin n)) :
    ∀ U : Finset (Fin n), (∀ s ∈ S, ∀ t ∈ S, s ≠ t → Disjoint (nbr G s ∩ U) (nbr G t ∩ U)) →
      (∀ s ∈ S, (nbr G s ∩ U).card ≤ Δ') →
      (∑ V ∈ U.powerset, (2 : ℝ) ^ (TS G S V).card) ≤
        2 ^ U.card * (2 - (1 / 2 : ℝ) ^ Δ') ^ S.card := by
  induction S using Finset.induction_on with
  | empty => intro U _ _; simp [TS]
  | @insert s S hs ih =>
    intro U hdisj hle
    set N := nbr G s ∩ U with hN
    have hdisj' : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Disjoint (nbr G a ∩ (U \ N)) (nbr G b ∩ (U \ N)) := by
      intro a ha b hb hab
      exact (hdisj a (mem_insert_of_mem ha) b (mem_insert_of_mem hb) hab).mono
        (inter_subset_inter_left sdiff_subset) (inter_subset_inter_left sdiff_subset)
    have hle' : ∀ a ∈ S, (nbr G a ∩ (U \ N)).card ≤ Δ' := fun a ha =>
      (card_le_card (inter_subset_inter_left sdiff_subset)).trans (hle a (mem_insert_of_mem ha))
    have ih' := ih (U \ N) hdisj' hle'
    rw [sum_powerset_split U N]

    have key : ∀ V1 ∈ (U \ N).powerset, ∀ V2 ∈ (U ∩ N).powerset,
        (2 : ℝ) ^ (TS G (insert s S) (V1 ∪ V2)).card =
          2 ^ (TS G S V1).card * (if V2.Nonempty then 2 else 1) := by
      intro V1 hV1 V2 hV2
      rw [mem_powerset] at hV1 hV2
      have hS : TS G (insert s S) (V1 ∪ V2) = (if V2.Nonempty then insert s (TS G S V1) else TS G S V1) := by
        ext t; simp only [TS, mem_filter, mem_insert]
        have hV2N : V2 ⊆ N := hV2.trans inter_subset_right
        constructor
        · rintro ⟨rfl | ht, hne⟩
          · split_ifs with h; exact mem_insert_self _ _
            exfalso; obtain ⟨v, hv⟩ := hne; simp only [mem_inter, mem_union] at hv
            rcases hv.1 with h1 | h1
            · exact (mem_sdiff.1 (hV1 h1)).2 (mem_inter.2 ⟨hv.2, (mem_sdiff.1 (hV1 h1)).1⟩)
            · exact h ⟨v, h1⟩
          · have : (V1 ∩ nbr G t).Nonempty := by
              obtain ⟨v, hv⟩ := hne; simp only [mem_inter, mem_union] at hv
              rcases hv.1 with h1 | h1
              · exact ⟨v, mem_inter.2 ⟨h1, hv.2⟩⟩
              · exfalso
                have hts : t ≠ s := fun e => hs (e ▸ ht)
                have hvN := hV2N h1
                have hU : v ∈ U := (mem_inter.1 hvN).2
                exact disjoint_left.1 (hdisj t (mem_insert_of_mem ht) s (mem_insert_self _ _) hts)
                  (mem_inter.2 ⟨hv.2, hU⟩) hvN
            split_ifs <;> simp [ht, this]
        · intro h
          split_ifs at h with h2
          · rcases mem_insert.1 h with rfl | h
            · obtain ⟨v, hv⟩ := h2
              exact ⟨Or.inl rfl, v, mem_inter.2 ⟨mem_union_right _ hv, (mem_inter.1 (hV2N hv)).1⟩⟩
            · obtain ⟨ht, v, hv⟩ := mem_filter.1 h
              exact ⟨Or.inr ht, v, mem_inter.2 ⟨mem_union_left _ (mem_inter.1 hv).1, (mem_inter.1 hv).2⟩⟩
          · obtain ⟨ht, v, hv⟩ := mem_filter.1 h
            exact ⟨Or.inr ht, v, mem_inter.2 ⟨mem_union_left _ (mem_inter.1 hv).1, (mem_inter.1 hv).2⟩⟩
      rw [hS]
      split_ifs with h
      · rw [card_insert_of_notMem (show s ∉ TS G S V1 from fun h' => hs (mem_filter.1 h').1), pow_succ]
      · simp
    rw [sum_congr rfl fun V1 hV1 => sum_congr rfl fun V2 hV2 => key V1 hV1 V2 hV2]
    simp_rw [← mul_sum]
    rw [← sum_mul]
    have hsplit : ∑ V2 ∈ (U ∩ N).powerset, (if V2.Nonempty then (2 : ℝ) else 1) =
        2 * 2 ^ N.card - 1 := by
      have e : U ∩ N = N := by rw [hN]; exact inter_eq_right.2 inter_subset_right
      rw [e]
      have h3 : ∀ V2 : Finset (Fin n), (if V2.Nonempty then (2 : ℝ) else 1) =
          2 - if V2 = ∅ then 1 else 0 := by
        intro V2; rcases V2.eq_empty_or_nonempty with h | h
        · subst h; norm_num
        · rw [if_pos h, if_neg h.ne_empty]; norm_num
      rw [sum_congr rfl (fun V2 _ => h3 V2), sum_sub_distrib, sum_const, card_powerset,
        sum_ite_eq' N.powerset ∅, if_pos (empty_mem_powerset _)]
      simp; ring
    rw [hsplit]
    have hNle : N.card ≤ Δ' := hle s (mem_insert_self _ _)
    have hUc : U.card = (U \ N).card + N.card := by
      have hNU : N ⊆ U := inter_subset_right
      have := card_sdiff_add_card_eq_card hNU; omega
    rw [card_insert_of_notMem hs, hUc, pow_add, pow_succ]
    have hc : (2 : ℝ) * 2 ^ N.card - 1 ≤ 2 ^ N.card * (2 - (1 / 2 : ℝ) ^ Δ') := by
      have h1 : (1 / 2 : ℝ) ^ Δ' ≤ (1 / 2) ^ N.card :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hNle
      have h2 : (2 : ℝ) ^ N.card * (1 / 2) ^ N.card = 1 := by
        rw [← mul_pow]; norm_num
      nlinarith [pow_pos (show (0:ℝ) < 2 by norm_num) N.card]
    have hpos : (0 : ℝ) ≤ 2 * 2 ^ N.card - 1 := by
      have : (1 : ℝ) ≤ 2 ^ N.card := one_le_pow₀ (by norm_num); linarith
    have hc0 : (0 : ℝ) ≤ 2 - (1 / 2 : ℝ) ^ Δ' := by
      have : (1 / 2 : ℝ) ^ Δ' ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num); linarith
    calc (∑ V1 ∈ (U \ N).powerset, (2 : ℝ) ^ (TS G S V1).card) * (2 * 2 ^ N.card - 1)
        ≤ (2 ^ (U \ N).card * (2 - (1 / 2 : ℝ) ^ Δ') ^ S.card) * (2 ^ N.card * (2 - (1 / 2 : ℝ) ^ Δ')) :=
          mul_le_mul ih' hc hpos (by positivity)
      _ = _ := by ring

end KColoringFaster.ZB
end

section
open Classical

namespace KColoringFaster.ZB
open KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc KColoringFaster.RAM

noncomputable def firstf (cx : Cx) (e : ℕ) : ℤ := if IsFirst cx.I e then 1 else 0

def SFst (cx : Cx) (a : ℕ) : Prop := a = 35 ∨ a = 36 ∨ a = 37 ∨ Sl cx 13 a

theorem first_ht (cx : Cx) (hR : RoomA cx) (σ0 : ℕ → ℤ) (hB0 : Base cx σ0) (h23 : σ0 23 = NE cx.I)
    (hcol : Arr cx 12 (NE cx.I) (fun e => (val cx.I e : ℤ)) σ0) :
    SHT cx.W FIRST (· = σ0) (fun σ => Fr σ0 (SFst cx) σ ∧ Arr cx 13 (NE cx.I) (firstf cx) σ)
      (forCost (NE cx.I) 1 (2 + forCost (NE cx.I) 1 38 + 9)) := by
  unfold RoomA at hR
  have hZ := cx.Z_eq; have hNE := cx.NE_le
  have hSW : ∀ a, SFst cx a → Wr cx a := by
    intro a h; unfold SFst at h; rcases h with h | h | h | h
    · unfold Wr; omega
    · unfold Wr; omega
    · unfold Wr; omega
    · exact Sl_wr cx h
  have hcolF : ∀ σ, Fr σ0 (SFst cx) σ → ∀ j < NE cx.I, σ (cx.ar 12 j) = val cx.I j := by
    intro σ hF j hj
    rw [hF _ (by unfold SFst Sl Cx.ar; omega)]; exact hcol j hj
  let I1 : ℕ → ℕ → (ℕ → ℤ) → Prop := fun e j σ => Fr σ0 (SFst cx) σ ∧ σ 35 = e ∧
    Arr cx 13 e (firstf cx) σ ∧ σ 37 = if ∀ j' < j, val cx.I j' ≠ val cx.I e then 1 else 0
  have hinner : ∀ e < NE cx.I, SHT cx.W (St.forL 36 (.v 35)
      (St.ifEq (RA 12 36) (RA 12 35) (.asg 37 (.c 0)) .skip))
      (fun σ => Fr σ0 (SFst cx) σ ∧ σ 35 = e ∧ Arr cx 13 e (firstf cx) σ ∧ σ 37 = 1)
      (fun σ => I1 e e σ ∧ σ 36 = e) (forCost e 1 38) := by
    intro e he
    refine (SHT.forL e (I1 e) (Tb := 38) (by norm_num) (by simp [Ex.depth]) (by omega) ?_ ?_ ?_ ?_).cost_le
      (by simp [RA, AR, Ex.size])
    · rintro σ ⟨hF, h35, hA, h37⟩
      refine ⟨hF.upd (by unfold SFst; omega) _, by rw [upd_ne (by omega)]; exact h35,
        hA.upd (fun i hi => by unfold Cx.ar; omega) _, ?_⟩
      rw [upd_ne (by omega), h37]; simp
    · rintro j σ _ ⟨_, h35, _, _⟩; exact ⟨by norm_num [Ex.ok], h35⟩
    · rintro j σ z ⟨hF, h35, hA, h37⟩
      exact ⟨hF.upd (by unfold SFst; omega) _, by rw [upd_ne (by omega)]; exact h35,
        hA.upd (fun i hi => by unfold Cx.ar; omega) _, by rw [upd_ne (by omega)]; exact h37⟩
    · intro j hj
      apply SHT.pin; rintro σ1 ⟨⟨hF, h35, hA, h37⟩, h36⟩
      have hB := hF.base hB0 hSW
      have ea : EV cx.W σ1 (RA 12 36) (val cx.I j) :=
        EV_RA hB (by norm_num) h36 (by unfold Cx.ar; omega) (hcolF σ1 hF j (by omega))
      have eb : EV cx.W σ1 (RA 12 35) (val cx.I e) :=
        EV_RA hB (by norm_num) h35 (by unfold Cx.ar; omega) (hcolF σ1 hF e he)
      refine (SHT.ifEq (T1 := 2) (T2 := 0) (by simp [RA_depth]) (by simp [RA_depth])
        (by rintro σ rfl; exact ⟨ea.1, eb.1⟩) ?_ ?_).cost_le (by simp [RA, AR, Ex.size])
      · apply SHT.asgV (by simp [Ex.depth])
        rintro σ ⟨rfl, heq⟩
        rw [ea.2, eb.2] at heq
        have heq' : val cx.I j = val cx.I e := by exact_mod_cast heq
        refine ⟨by norm_num, 0, EV.c0, ⟨⟨hF.upd (by unfold SFst; omega) _,
          by rw [upd_ne (by omega)]; exact h35, hA.upd (fun i hi => by unfold Cx.ar; omega) _, ?_⟩,
          by rw [upd_ne (by omega)]; exact h36⟩⟩
        rw [Function.update_self, if_neg]; push Not; exact ⟨j, by omega, heq'⟩
      · apply (SHT.skip _).mono _ (fun _ h => h) le_rfl
        rintro σ ⟨rfl, hne⟩
        rw [ea.2, eb.2] at hne
        have hne' : val cx.I j ≠ val cx.I e := fun h => hne (by rw [h])
        refine ⟨⟨hF, h35, hA, ?_⟩, h36⟩
        rw [h37]
        by_cases hall : ∀ j' < j, val cx.I j' ≠ val cx.I e
        · rw [if_pos hall, if_pos]; intro j' hj'
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h | h; exact hall j' h; exact h ▸ hne'
        · rw [if_neg hall, if_neg]; intro h; exact hall fun j' hj' => h j' (by omega)
  refine (SHT.forL (NE cx.I) (fun e σ => Fr σ0 (SFst cx) σ ∧ Arr cx 13 e (firstf cx) σ)
    (by norm_num) (by simp [Ex.depth]) (by omega) ?_ ?_ ?_ ?_).mono (fun _ h => h)
    (fun σ h => h.1) le_rfl
  · rintro σ rfl
    exact ⟨Fr.rfl'.upd (by unfold SFst; omega) _, fun i hi => absurd hi (by omega)⟩
  · rintro e σ _ ⟨hF, _⟩
    have := hF 23 (by unfold SFst Sl Cx.ar; omega)
    exact ⟨by norm_num [Ex.ok], by simp [Ex.eval, this, h23]⟩
  · rintro e σ z ⟨hF, hA⟩
    exact ⟨hF.upd (by unfold SFst; omega) _, hA.upd (fun i hi => by unfold Cx.ar; omega) _⟩
  · intro e he
    have s1 : SHT cx.W (.asg 37 (.c 1)) (fun σ => (Fr σ0 (SFst cx) σ ∧ Arr cx 13 e (firstf cx) σ) ∧ σ 35 = e)
        (fun σ => Fr σ0 (SFst cx) σ ∧ σ 35 = e ∧ Arr cx 13 e (firstf cx) σ ∧ σ 37 = 1) 2 := by
      apply SHT.asgV (by simp [Ex.depth])
      rintro σ ⟨⟨hF, hA⟩, h35⟩
      exact ⟨by norm_num, 1, EV.c1 (by omega), hF.upd (by unfold SFst; omega) _,
        by rw [upd_ne (by omega)]; exact h35, hA.upd (fun i hi => by unfold Cx.ar; omega) _,
        Function.update_self _ _ _⟩
    have s3 : SHT cx.W (WA 13 35 (.v 37)) (fun σ => I1 e e σ ∧ σ 36 = e)
        (fun σ => (Fr σ0 (SFst cx) σ ∧ Arr cx 13 (e + 1) (firstf cx) σ) ∧ σ 35 = e) 9 := by
      apply (SHT.waV (by simp [Ex.depth]) _).cost_le (by simp [AR, Ex.size])
      rintro σ ⟨⟨hF, h35, hA, h37⟩, _⟩
      refine ⟨hF.base hB0 hSW, by norm_num, e, _, h35, by unfold Cx.ar; omega,
        EV.v (by norm_num) h37, ⟨hF.upd (Or.inr (Or.inr (Or.inr (Sl_ar cx (by omega))))) _,
          hA.snoc (by unfold firstf IsFirst; congr)⟩, by rw [upd_ne (by unfold Cx.ar; omega)]; exact h35⟩
    exact (SHT.seq s1 (SHT.seq ((hinner e he).cost_le (forCost_monoN' he.le)) s3)).cost_le (by omega)

noncomputable def adjf (cx : Cx) (i j : ℕ) : ℤ := if adjN cx.I i j then 1 else 0
noncomputable def degf (cx : Cx) (v : ℕ) : ℤ := ∑ j ∈ Finset.range cx.I.n, adjf cx v j

theorem adjf_nn (cx : Cx) (i j : ℕ) : 0 ≤ adjf cx i j := by unfold adjf; split_ifs <;> norm_num
theorem adjf_le (cx : Cx) (i j : ℕ) : adjf cx i j ≤ 1 := by unfold adjf; split_ifs <;> norm_num

theorem sum_adjf_le (cx : Cx) (v k : ℕ) : 0 ≤ ∑ j ∈ Finset.range k, adjf cx v j ∧
    ∑ j ∈ Finset.range k, adjf cx v j ≤ k := by
  constructor
  · exact Finset.sum_nonneg fun j _ => adjf_nn cx v j
  · calc ∑ j ∈ Finset.range k, adjf cx v j ≤ ∑ j ∈ Finset.range k, (1 : ℤ) :=
          Finset.sum_le_sum fun j _ => adjf_le cx v j
      _ = k := by simp

def SDeg (cx : Cx) (a : ℕ) : Prop := (35 ≤ a ∧ a ≤ 37) ∨ Sl cx 2 a

theorem SDeg_wr (cx : Cx) (a : ℕ) (h : SDeg cx a) : Wr cx a := by
  rcases h with h | h; · unfold Wr; omega
  · exact Sl_wr cx h

theorem deg_ht (cx : Cx) (hR : RoomA cx) (σ0 : ℕ → ℤ) (hB0 : Base cx σ0) :
    SHT cx.W DEG (· = σ0)
      (fun σ => (Fr σ0 (SDeg cx) σ ∧ Arr cx 2 cx.I.n (degf cx) σ) ∧ σ 35 = cx.I.n)
      (forCost cx.I.n 1 (2 + forCost cx.I.n 1 13 + 9)) := by
  unfold RoomA at hR
  have hZ := cx.Z_eq; have hnL := cx.n_le_L
  refine (fill_ht (r := 37) (TB := 2 + forCost cx.I.n 1 13) cx.I.n (fun σ => Fr σ0 (SDeg cx) σ) (degf cx) (by norm_num) (by norm_num)
    (by norm_num) (by simp [Ex.depth]) (by omega) hnL (by unfold Cx.ar; omega)
    (fun σ z h => h.upd (Or.inl (by omega)) z)
    (fun σ z k hk h => h.upd (Or.inr (Sl_ar cx (by omega))) z)
    (fun σ h => h.base hB0 (SDeg_wr cx)) ?_ ?_).mono (by rintro σ rfl; exact Fr.rfl')
      (fun _ h => h) (by simp [AR, Ex.size])
  · intro σ h
    have h21 := (h.base hB0 (SDeg_wr cx)).h21
    exact ⟨by norm_num [Ex.ok], by simp [Ex.eval, h21]⟩
  · intro v hv
    let P : (ℕ → ℤ) → Prop := fun σ => (Fr σ0 (SDeg cx) σ ∧ Arr cx 2 v (degf cx) σ) ∧ σ 35 = v
    have hPu : ∀ σ (z : ℤ) a, 35 < a → a ≤ 37 → P σ → P (Function.update σ a z) :=
      fun σ z a h1 h2 ⟨⟨hF, hA⟩, h35⟩ => ⟨⟨hF.upd (Or.inl (by omega)) z,
        hA.upd (fun k hk => by unfold Cx.ar; omega) z⟩, by rw [upd_ne (by omega)]; exact h35⟩
    have s1 : SHT cx.W (.asg 37 (.c 0)) P (fun σ => P σ ∧ σ 37 = ∑ j ∈ Finset.range 0, adjf cx v j) 2 := by
      apply SHT.asgV (by simp [Ex.depth])
      intro σ hP
      exact ⟨by norm_num, 0, EV.c0, hPu σ 0 37 (by norm_num) le_rfl hP, by simp⟩
    have s2 := fold_ht (W := cx.W) (i := 36) (r := 37) (hi := .v 21) (E := .add (.v 37) (ADJ 35 36)) cx.I.n P
      (fun k => ∑ j ∈ Finset.range k, adjf cx v j) (by norm_num) (by norm_num) (by norm_num)
      (by simp [Ex.depth]) (by simp [Ex.depth, ADJ_depth]) (by omega)
      (fun σ z hP => hPu σ z 36 (by norm_num) (by norm_num) hP)
      (fun σ z hP => hPu σ z 37 (by norm_num) le_rfl hP)
      (fun σ ⟨⟨hF, _⟩, _⟩ => ⟨by norm_num [Ex.ok], by
        simp [Ex.eval, (hF.base hB0 (SDeg_wr cx)).h21]⟩)
      (by
        intro j hj σ ⟨⟨hF, _⟩, h35⟩ h36 h37
        have hB := hF.base hB0 (SDeg_wr cx)
        have hb := sum_adjf_le cx v (j + 1)
        rw [Finset.sum_range_succ] at hb ⊢
        exact EV.add (EV.v (by norm_num) h37)
          (EV_ADJ hB 35 36 v j ⟨by norm_num, by norm_num⟩ h35 h36 hv hj (by omega))
          (nabN (B := j + 1) hb.1 (by exact_mod_cast hb.2) (by omega)))
    refine (SHT.seq s1 (s2.mono (fun σ h => h) ?_ le_rfl)).cost_le (by simp [ADJ, Ex.size])
    rintro σ ⟨⟨⟨⟨hF, hA⟩, h35⟩, h37⟩, _⟩
    exact ⟨⟨hF, hA, h37⟩, h35⟩

open ListBootstrap.ZD in
section
variable {n : ℕ} (G : SimpleGraph (Fin n))

theorem gInd_lt (cand : Finset (Fin n)) : ∀ m (v : Fin n), v ∈ gInd G cand m → v.val < m
  | 0, v, h => by simp [gInd] at h
  | m + 1, v, h => by
    rw [gInd_succ] at h
    split_ifs at h with h1 h2
    · rcases Finset.mem_insert.1 h with rfl | h
      · simp
      · have := gInd_lt cand m v h; omega
    · have := gInd_lt cand m v h; omega
    · have := gInd_lt cand m v h; omega

theorem gInd_stab (cand : Finset (Fin n)) (v : Fin n) :
    ∀ m, v.val < m → (v ∈ gInd G cand m ↔ v ∈ gInd G cand (v.val + 1))
  | 0, h => absurd h (by omega)
  | m + 1, h => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
    · rw [← gInd_stab cand v m h, gInd_succ]
      split_ifs with h1 h2
      · rw [Finset.mem_insert]
        constructor
        · rintro (e | e); · exact absurd (congrArg Fin.val e) (by simp; omega)
          · exact e
        · exact Or.inr
      · exact Iff.rfl
      · exact Iff.rfl
    · rw [h]

theorem mem_gInd_iff (cand : Finset (Fin n)) (v : Fin n) :
    v ∈ gInd G cand n ↔ v ∈ cand ∧ ∀ u : Fin n, u.val < v.val → u ∈ gInd G cand n → ¬ G.Adj u v := by
  rw [gInd_stab G cand v n v.isLt, gInd_succ, dif_pos v.isLt]
  have e : (⟨v.val, v.isLt⟩ : Fin n) = v := rfl
  have hst : ∀ u : Fin n, u.val < v.val → (u ∈ gInd G cand n ↔ u ∈ gInd G cand v.val) := by
    intro u hu
    rw [gInd_stab G cand u n u.isLt, gInd_stab G cand u v.val hu]
  split_ifs with h1
  · simp only [e] at h1 ⊢
    refine iff_of_true (Finset.mem_insert_self _ _) ⟨h1.1, fun u hu hS => h1.2 u ((hst u hu).1 hS)⟩
  · simp only [e] at h1 ⊢
    refine iff_of_false (fun h => ?_) (fun h => h1 ⟨h.1, fun u hu => h.2 u
      (gInd_lt G cand _ u hu) ((hst u (gInd_lt G cand _ u hu)).2 hu)⟩)
    have := gInd_lt G cand _ v h; omega
end

noncomputable def ind01 {n : ℕ} (s : Finset (Fin n)) (v : ℕ) : ℤ :=
  if h : v < n then (if (⟨v, h⟩ : Fin n) ∈ s then 1 else 0) else 0

theorem ind01_01 {n : ℕ} (s : Finset (Fin n)) (v : ℕ) : ind01 s v = 0 ∨ ind01 s v = 1 := by
  unfold ind01; split_ifs <;> simp

noncomputable def candF (cx : Cx) (Δ' : ℕ) : Finset (Fin cx.I.n) :=
  Finset.univ.filter fun v => degf cx v.val ≤ Δ'
noncomputable def SS (cx : Cx) (Δ' : ℕ) : Finset (Fin cx.I.n) :=
  ListBootstrap.ZD.gInd cx.I.G (candF cx Δ') cx.I.n
noncomputable def inSf (cx : Cx) (Δ' : ℕ) (v : ℕ) : ℤ := ind01 (SS cx Δ') v
noncomputable def lowf (cx : Cx) (Δ' : ℕ) (v : ℕ) : ℤ := if degf cx v ≤ Δ' then 1 else 0

theorem adjf_fin (cx : Cx) (u v : Fin cx.I.n) : adjf cx u.val v.val = if cx.I.G.Adj u v then 1 else 0 := by
  unfold adjf adjN
  by_cases h : cx.I.G.Adj u v
  · rw [if_pos ⟨u.isLt, v.isLt, h⟩, if_pos h]
  · rw [if_neg (fun ⟨_, _, h'⟩ => h h'), if_neg h]

theorem prod_01 {k : ℕ} (f : ℕ → ℤ) (h : ∀ i < k, f i = 0 ∨ f i = 1) :
    ∏ i ∈ Finset.range k, f i = if ∀ i < k, f i = 1 then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih (fun i hi => h i (by omega))]
    rcases h k (by omega) with hk | hk
    · rw [hk, mul_zero, if_neg (fun h' => by have := h' k (by omega); omega)]
    · rw [hk, mul_one]
      congr 1; apply propext; constructor
      · intro h' i hi; rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl; exact h' i hi; exact hk
      · intro h' i hi; exact h' i (by omega)

theorem inSf_rec (cx : Cx) (Δ' : ℕ) (v : ℕ) (hv : v < cx.I.n) :
    inSf cx Δ' v = lowf cx Δ' v * ∏ u ∈ Finset.range v, (1 - inSf cx Δ' u * adjf cx u v) := by
  have h01 : ∀ u < v, (1 - inSf cx Δ' u * adjf cx u v) = 0 ∨ (1 - inSf cx Δ' u * adjf cx u v) = 1 := by
    intro u _
    rcases ind01_01 (SS cx Δ') u with h | h <;> unfold inSf <;> rw [h] <;> unfold adjf <;> split_ifs <;> simp
  rw [prod_01 _ h01]
  unfold inSf ind01 lowf
  rw [dif_pos hv]
  have key := mem_gInd_iff cx.I.G (candF cx Δ') ⟨v, hv⟩
  unfold SS
  by_cases hm : (⟨v, hv⟩ : Fin cx.I.n) ∈ ListBootstrap.ZD.gInd cx.I.G (candF cx Δ') cx.I.n
  · rw [if_pos hm]
    obtain ⟨hc, hall⟩ := key.1 hm
    have hd : degf cx v ≤ Δ' := by simpa [candF] using hc
    rw [if_pos hd, if_pos, mul_one]
    intro u hu
    have hun : u < cx.I.n := by omega
    rw [dif_pos hun]
    have hu' := hall ⟨u, hun⟩ hu
    by_cases hS : (⟨u, hun⟩ : Fin cx.I.n) ∈ ListBootstrap.ZD.gInd cx.I.G (candF cx Δ') cx.I.n
    · rw [if_pos hS, adjf_fin cx ⟨u, hun⟩ ⟨v, hv⟩, if_neg (hu' hS)]; simp
    · rw [if_neg hS]; simp
  · rw [if_neg hm]
    by_cases hd : degf cx v ≤ Δ'
    · rw [if_pos hd, if_neg, mul_zero]
      intro hall; apply hm; refine key.2 ⟨by simpa [candF] using hd, fun u hu hS h' => ?_⟩
      have := hall u.val hu
      rw [dif_pos u.isLt, if_pos hS, adjf_fin cx u ⟨v, hv⟩, if_pos h'] at this; simp at this
    · rw [if_neg hd, zero_mul]

def SGI (cx : Cx) (a : ℕ) : Prop := (35 ≤ a ∧ a ≤ 37) ∨ Sl cx 3 a

theorem SGI_wr (cx : Cx) (a : ℕ) (h : SGI cx a) : Wr cx a := by
  rcases h with h | h; · unfold Wr; omega
  · exact Sl_wr cx h

theorem gind_ht (cx : Cx) (Δ' : ℕ) (hR : RoomA cx) (hΔ : Δ' < 2 ^ cx.W) (σ0 : ℕ → ℤ) (hB0 : Base cx σ0)
    (hdeg : Arr cx 2 cx.I.n (degf cx) σ0) :
    SHT cx.W (GIND Δ') (· = σ0)
      (fun σ => (Fr σ0 (SGI cx) σ ∧ Arr cx 3 cx.I.n (inSf cx Δ') σ) ∧ σ 35 = cx.I.n)
      (forCost cx.I.n 1 (40 + forCost cx.I.n 1 24 + 9)) := by
  unfold RoomA at hR
  have hZ := cx.Z_eq; have hnL := cx.n_le_L
  refine (fill_ht (r := 37) (TB := 40 + forCost cx.I.n 1 24) cx.I.n (fun σ => Fr σ0 (SGI cx) σ)
    (inSf cx Δ') (by norm_num) (by norm_num)
    (by norm_num) (by simp [Ex.depth]) (by omega) hnL (by unfold Cx.ar; omega)
    (fun σ z h => h.upd (Or.inl (by omega)) z)
    (fun σ z k hk h => h.upd (Or.inr (Sl_ar cx (by omega))) z)
    (fun σ h => h.base hB0 (SGI_wr cx)) ?_ ?_).mono (by rintro σ rfl; exact Fr.rfl')
      (fun _ h => h) (by simp [AR, Ex.size])
  · intro σ h
    have h21 := (h.base hB0 (SGI_wr cx)).h21
    exact ⟨by norm_num [Ex.ok], by simp [Ex.eval, h21]⟩
  · intro v hv
    let P : (ℕ → ℤ) → Prop := fun σ => (Fr σ0 (SGI cx) σ ∧ Arr cx 3 v (inSf cx Δ') σ) ∧ σ 35 = v
    have hPu : ∀ σ (z : ℤ) a, 35 < a → a ≤ 37 → P σ → P (Function.update σ a z) :=
      fun σ z a h1 h2 ⟨⟨hF, hA⟩, h35⟩ => ⟨⟨hF.upd (Or.inl (by omega)) z,
        hA.upd (fun k hk => by unfold Cx.ar; omega) z⟩, by rw [upd_ne (by omega)]; exact h35⟩
    let acc : ℕ → ℤ := fun k => lowf cx Δ' v * ∏ u ∈ Finset.range k, (1 - inSf cx Δ' u * adjf cx u v)
    have acc01 : ∀ k ≤ v, acc k = 0 ∨ acc k = 1 := by
      intro k hk
      have : ∀ u < k, (1 - inSf cx Δ' u * adjf cx u v) = 0 ∨ (1 - inSf cx Δ' u * adjf cx u v) = 1 := by
        intro u _
        rcases ind01_01 (SS cx Δ') u with h | h <;> unfold inSf <;> rw [h] <;> unfold adjf <;>
          split_ifs <;> simp
      show lowf cx Δ' v * _ = 0 ∨ lowf cx Δ' v * _ = 1
      rw [prod_01 _ this]; unfold lowf; split_ifs <;> simp
    have s1 : SHT cx.W (.ite (RA 2 35) (.c Δ') (.asg 37 (.c 1)) (.asg 37 (.c 0))) P
        (fun σ => P σ ∧ σ 37 = acc 0) 40 := by
      refine (SHT.ite (T1 := 2) (T2 := 2) (by simp [RA_depth]) (by simp [Ex.depth]) ?_ ?_ ?_).cost_le
        (by simp [RA, AR, Ex.size])
      · rintro σ ⟨⟨hF, _⟩, h35⟩
        have hB := hF.base hB0 (SGI_wr cx)
        refine ⟨(EV_RA hB (by norm_num) h35 (by unfold Cx.ar; omega)
          ((hF _ (by unfold SGI Sl Cx.ar; omega)).trans (hdeg v hv))).1, ?_⟩
        show (Δ' : ℤ).natAbs < _; simpa using hΔ
      · apply SHT.asgV (by simp [Ex.depth])
        rintro σ ⟨hP, hle⟩
        have hB := hP.1.1.base hB0 (SGI_wr cx)
        have hrd := EV_RA hB (by norm_num) hP.2 (by unfold Cx.ar; omega)
          ((hP.1.1 _ (by unfold SGI Sl Cx.ar; omega)).trans (hdeg v hv))
        rw [hrd.2] at hle
        refine ⟨by norm_num, 1, EV.c1 (by omega), hPu σ 1 37 (by norm_num) le_rfl hP, ?_⟩
        simp only [Function.update_self, acc, lowf, Finset.prod_range_zero, mul_one]
        rw [if_pos (by simpa [Ex.eval] using hle)]
      · apply SHT.asgV (by simp [Ex.depth])
        rintro σ ⟨hP, hle⟩
        have hB := hP.1.1.base hB0 (SGI_wr cx)
        have hrd := EV_RA hB (by norm_num) hP.2 (by unfold Cx.ar; omega)
          ((hP.1.1 _ (by unfold SGI Sl Cx.ar; omega)).trans (hdeg v hv))
        rw [hrd.2] at hle
        refine ⟨by norm_num, 0, EV.c0, hPu σ 0 37 (by norm_num) le_rfl hP, ?_⟩
        simp only [Function.update_self, acc, lowf, Finset.prod_range_zero, mul_one]
        rw [if_neg (by simpa [Ex.eval] using hle)]
    have s2 := fold_ht (W := cx.W) (i := 36) (r := 37) (hi := .v 35)
      (E := .mul (.v 37) (.sub (.c 1) (.mul (RA 3 36) (ADJ 36 35)))) v P acc
      (by norm_num) (by norm_num) (by norm_num)
      (by simp [Ex.depth]) (by simp [Ex.depth, ADJ_depth, RA_depth]) (by omega)
      (fun σ z hP => hPu σ z 36 (by norm_num) (by norm_num) hP)
      (fun σ z hP => hPu σ z 37 (by norm_num) le_rfl hP)
      (fun σ ⟨_, h35⟩ => ⟨by norm_num [Ex.ok], by simp [Ex.eval, h35]⟩)
      (by
        intro u hu σ ⟨⟨hF, hA⟩, h35⟩ h36 h37
        have hB := hF.base hB0 (SGI_wr cx)
        have e1 : EV cx.W σ (RA 3 36) (inSf cx Δ' u) :=
          EV_RA hB (by norm_num) h36 (by unfold Cx.ar; omega) (hA u hu)
        have e2 := EV_ADJ hB 36 35 u v ⟨by norm_num, by norm_num⟩ h36 h35 (by omega) hv (by omega)
        have hi01 : B01 (inSf cx Δ' u) := ind01_01 (SS cx Δ') u
        have ha01 : B01 (adjf cx u v) := B01.ite _
        have hacc : B01 (acc u) := acc01 u hu.le
        have e3 := EV.mul e1 e2 ((hi01.mul ha01).nab (by omega))
        have e4 := EV.sub (EV.c1 (σ := σ) (W := cx.W) (by omega)) e3 ((hi01.mul ha01).one_sub.nab (by omega))
        have e5 := EV.mul (EV.v (by norm_num) h37) e4 (hacc.mul (hi01.mul ha01).one_sub |>.nab (by omega))
        refine e5.eq ?_
        show acc u * _ = lowf cx Δ' v * _
        simp only [acc, Finset.prod_range_succ]; unfold adjf; ring)
    refine (SHT.seq s1 (s2.mono (fun σ h => h) ?_ le_rfl)).cost_le ?_
    · rintro σ ⟨⟨⟨⟨hF, hA⟩, h35⟩, h37⟩, _⟩
      exact ⟨⟨hF, hA, h37.trans (inSf_rec cx Δ' v hv).symm⟩, h35⟩
    · have : forCost v 1 24 ≤ forCost cx.I.n 1 24 := forCost_monoN' hv.le
      simp [RA, AR, ADJ, Ex.size]; omega

end KColoringFaster.ZB
end

section
open Classical

namespace KColoringFaster.ZB
open KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc KColoringFaster.RAM

noncomputable def degSf (cx : Cx) (Δ' : ℕ) (u : ℕ) : ℤ :=
  ∑ s ∈ Finset.range cx.I.n, inSf cx Δ' s * adjf cx s u

theorem sum_01_le {k : ℕ} (f : ℕ → ℤ) (h : ∀ i < k, B01 (f i)) (j : ℕ) (hj : j ≤ k) :
    0 ≤ ∑ i ∈ Finset.range j, f i ∧ ∑ i ∈ Finset.range j, f i ≤ j := by
  constructor
  · exact Finset.sum_nonneg fun i hi => by
      rcases h i (by simp at hi; omega) with e | e <;> rw [e] <;> norm_num
  · calc ∑ i ∈ Finset.range j, f i ≤ ∑ i ∈ Finset.range j, (1 : ℤ) :=
          Finset.sum_le_sum fun i hi => by
            rcases h i (by simp at hi; omega) with e | e <;> rw [e] <;> norm_num
      _ = j := by simp

def SDS (cx : Cx) (a : ℕ) : Prop := (35 ≤ a ∧ a ≤ 37) ∨ Sl cx 4 a

theorem SDS_wr (cx : Cx) (a : ℕ) (h : SDS cx a) : Wr cx a := by
  rcases h with h | h; · unfold Wr; omega
  · exact Sl_wr cx h

theorem degs_ht (cx : Cx) (Δ' : ℕ) (hR : RoomA cx) (σ0 : ℕ → ℤ) (hB0 : Base cx σ0)
    (hinS : Arr cx 3 cx.I.n (inSf cx Δ') σ0) :
    SHT cx.W DEGS (· = σ0)
      (fun σ => (Fr σ0 (SDS cx) σ ∧ Arr cx 4 cx.I.n (degSf cx Δ') σ) ∧ σ 35 = cx.I.n)
      (forCost cx.I.n 1 (2 + forCost cx.I.n 1 22 + 9)) := by
  unfold RoomA at hR
  have hZ := cx.Z_eq; have hnL := cx.n_le_L
  refine (fill_ht (r := 37) (TB := 2 + forCost cx.I.n 1 22) cx.I.n (fun σ => Fr σ0 (SDS cx) σ)
    (degSf cx Δ') (by norm_num) (by norm_num)
    (by norm_num) (by simp [Ex.depth]) (by omega) hnL (by unfold Cx.ar; omega)
    (fun σ z h => h.upd (Or.inl (by omega)) z)
    (fun σ z k hk h => h.upd (Or.inr (Sl_ar cx (by omega))) z)
    (fun σ h => h.base hB0 (SDS_wr cx)) ?_ ?_).mono (by rintro σ rfl; exact Fr.rfl')
      (fun _ h => h) (by simp [AR, Ex.size])
  · intro σ h
    have h21 := (h.base hB0 (SDS_wr cx)).h21
    exact ⟨by norm_num [Ex.ok], by simp [Ex.eval, h21]⟩
  · intro v hv
    let P : (ℕ → ℤ) → Prop := fun σ => (Fr σ0 (SDS cx) σ ∧ Arr cx 4 v (degSf cx Δ') σ) ∧ σ 35 = v
    have hPu : ∀ σ (z : ℤ) a, 35 < a → a ≤ 37 → P σ → P (Function.update σ a z) :=
      fun σ z a h1 h2 ⟨⟨hF, hA⟩, h35⟩ => ⟨⟨hF.upd (Or.inl (by omega)) z,
        hA.upd (fun k hk => by unfold Cx.ar; omega) z⟩, by rw [upd_ne (by omega)]; exact h35⟩
    let acc : ℕ → ℤ := fun k => ∑ s ∈ Finset.range k, inSf cx Δ' s * adjf cx s v
    have h01 : ∀ s < cx.I.n, B01 (inSf cx Δ' s * adjf cx s v) :=
      fun s _ => B01.mul (ind01_01 (SS cx Δ') s) (B01.ite _)
    have s1 : SHT cx.W (.asg 37 (.c 0)) P (fun σ => P σ ∧ σ 37 = acc 0) 2 := by
      apply SHT.asgV (by simp [Ex.depth])
      intro σ hP
      exact ⟨by norm_num, 0, EV.c0, hPu σ 0 37 (by norm_num) le_rfl hP, by simp [acc]⟩
    have s2 := fold_ht (W := cx.W) (i := 36) (r := 37) (hi := .v 21)
      (E := .add (.v 37) (.mul (RA 3 36) (ADJ 36 35))) cx.I.n P acc
      (by norm_num) (by norm_num) (by norm_num)
      (by simp [Ex.depth]) (by simp [Ex.depth, ADJ_depth, RA_depth]) (by omega)
      (fun σ z hP => hPu σ z 36 (by norm_num) (by norm_num) hP)
      (fun σ z hP => hPu σ z 37 (by norm_num) le_rfl hP)
      (fun σ ⟨⟨hF, _⟩, _⟩ => ⟨by norm_num [Ex.ok], by
        simp [Ex.eval, (hF.base hB0 (SDS_wr cx)).h21]⟩)
      (by
        intro j hj σ ⟨⟨hF, _⟩, h35⟩ h36 h37
        have hB := hF.base hB0 (SDS_wr cx)
        have e1 : EV cx.W σ (RA 3 36) (inSf cx Δ' j) :=
          EV_RA hB (by norm_num) h36 (by unfold Cx.ar; omega)
            ((hF _ (by unfold SDS Sl Cx.ar; omega)).trans (hinS j hj))
        have e2 : EV cx.W σ (ADJ 36 35) (adjf cx j v) :=
          (EV_ADJ hB 36 35 j v ⟨by norm_num, by norm_num⟩ h36 h35 hj hv (by omega)).eq
            (by unfold adjf; split_ifs <;> simp)
        have e3 := EV.mul e1 e2 ((h01 j hj).nab (by omega))
        have hb := sum_01_le _ h01 (j + 1) hj
        have e4 := EV.add (EV.v (by norm_num) h37) e3 (by
          rw [Finset.sum_range_succ] at hb
          exact nabN (B := j + 1) (by simpa [acc] using hb.1) (by simpa [acc] using hb.2) (by omega))
        refine e4.eq ?_
        simp only [acc, Finset.sum_range_succ])
    refine (SHT.seq s1 (s2.mono (fun σ h => h) ?_ le_rfl)).cost_le (by simp [RA, AR, ADJ, Ex.size])
    rintro σ ⟨⟨⟨⟨hF, hA⟩, h35⟩, h37⟩, _⟩
    exact ⟨⟨hF, hA, h37⟩, h35⟩

theorem ite01_eq_one {p : Prop} [Decidable p] : (if p then (1 : ℤ) else 0) = 1 ↔ p := by
  split_ifs with h <;> simp [h]

open ListBootstrap.ZD in
section
variable {n : ℕ} (G : SimpleGraph (Fin n))

theorem gDis_lt (S X : Finset (Fin n)) : ∀ m (v : Fin n), v ∈ gDis G S X m → v.val < m
  | 0, v, h => by simp [gDis] at h
  | m + 1, v, h => by
    rw [gDis_succ'] at h
    split_ifs at h with h1 h2
    · rcases Finset.mem_insert.1 h with rfl | h
      · simp
      · have := gDis_lt S X m v h; omega
    · have := gDis_lt S X m v h; omega
    · have := gDis_lt S X m v h; omega

theorem gDis_stab (S X : Finset (Fin n)) (v : Fin n) :
    ∀ m, v.val < m → (v ∈ gDis G S X m ↔ v ∈ gDis G S X (v.val + 1))
  | 0, h => absurd h (by omega)
  | m + 1, h => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | h
    · rw [← gDis_stab S X v m h, gDis_succ']
      split_ifs with h1 h2
      · rw [Finset.mem_insert]
        constructor
        · rintro (e | e); · exact absurd (congrArg Fin.val e) (by simp; omega)
          · exact e
        · exact Or.inr
      · exact Iff.rfl
      · exact Iff.rfl
    · rw [h]

theorem mem_gDis_iff (S X : Finset (Fin n)) (v : Fin n) :
    v ∈ gDis G S X n ↔ v ∈ S ∧ ∀ u : Fin n, u.val < v.val → u ∈ gDis G S X n →
      Disjoint (nbr G u \ X) (nbr G v \ X) := by
  rw [gDis_stab G S X v n v.isLt, gDis_succ', dif_pos v.isLt]
  have e : (⟨v.val, v.isLt⟩ : Fin n) = v := rfl
  have hst : ∀ u : Fin n, u.val < v.val → (u ∈ gDis G S X n ↔ u ∈ gDis G S X v.val) := by
    intro u hu
    rw [gDis_stab G S X u n u.isLt, gDis_stab G S X u v.val hu]
  split_ifs with h1
  · simp only [e] at h1 ⊢
    refine iff_of_true (Finset.mem_insert_self _ _) ⟨h1.1, fun u hu hS => h1.2 u ((hst u hu).1 hS)⟩
  · simp only [e] at h1 ⊢
    refine iff_of_false (fun h => ?_) (fun h => h1 ⟨h.1, fun u hu => h.2 u
      (gDis_lt G S X _ u hu) ((hst u (gDis_lt G S X _ u hu)).2 hu)⟩)
    have := gDis_lt G S X _ v h; omega
end

theorem degSf_eq (cx : Cx) (Δ' : ℕ) (u : Fin cx.I.n) :
    degSf cx Δ' u.val = ((ListBootstrap.ZD.degS cx.I.G (SS cx Δ') u : ℕ) : ℤ) := by
  unfold degSf ListBootstrap.ZD.degS
  rw [← Fin.sum_univ_eq_sum_range (fun s => inSf cx Δ' s * adjf cx s u.val)]
  have : ∀ s : Fin cx.I.n, inSf cx Δ' s.val * adjf cx s.val u.val =
      if s ∈ (SS cx Δ').filter (fun s => cx.I.G.Adj s u) then 1 else 0 := by
    intro s
    unfold inSf ind01; rw [dif_pos s.isLt, adjf_fin]
    by_cases h1 : s ∈ SS cx Δ' <;> by_cases h2 : cx.I.G.Adj s u <;> simp [h1, h2]
  rw [Finset.sum_congr rfl (fun s _ => this s), Finset.sum_boole]
  congr 2; ext; simp

noncomputable def KS (cx : Cx) (Δ' d : ℕ) : Finset (Fin cx.I.n) :=
  ListBootstrap.ZD.gDis cx.I.G (SS cx Δ') (ListBootstrap.ZD.V0d cx.I.G (SS cx Δ') d) cx.I.n
noncomputable def keptf (cx : Cx) (Δ' d : ℕ) (m : ℕ) : ℤ := ind01 (KS cx Δ' d) m
noncomputable def lef (cx : Cx) (Δ' d : ℕ) (u : ℕ) : ℤ := if degSf cx Δ' u ≤ d then 1 else 0
noncomputable def gdf (cx : Cx) (Δ' d m s u : ℕ) : ℤ :=
  1 - keptf cx Δ' d s * (adjf cx s u * adjf cx m u) * lef cx Δ' d u

theorem gdf_01 (cx : Cx) (Δ' d m s u : ℕ) : B01 (gdf cx Δ' d m s u) :=
  B01.one_sub (B01.mul (B01.mul (ind01_01 _ s) (B01.mul (B01.ite _) (B01.ite _))) (B01.ite _))

theorem keptf_rec (cx : Cx) (Δ' d m : ℕ) (hm : m < cx.I.n) :
    keptf cx Δ' d m = inSf cx Δ' m *
      ∏ s ∈ Finset.range m, ∏ u ∈ Finset.range cx.I.n, gdf cx Δ' d m s u := by
  have hin : ∀ s, ∏ u ∈ Finset.range cx.I.n, gdf cx Δ' d m s u =
      if ∀ u < cx.I.n, gdf cx Δ' d m s u = 1 then 1 else 0 := fun s => prod_01 _ (fun u _ => gdf_01 _ _ _ _ _ _)
  simp_rw [hin]
  rw [prod_01 _ (fun s _ => B01.ite _)]
  simp only [ite01_eq_one]
  set X := ListBootstrap.ZD.V0d cx.I.G (SS cx Δ') d
  have key := mem_gDis_iff cx.I.G (SS cx Δ') X ⟨m, hm⟩
  have hgd : ∀ s u : Fin cx.I.n, gdf cx Δ' d m s.val u.val = 1 ↔
      ¬ (s ∈ KS cx Δ' d ∧ cx.I.G.Adj s u ∧ cx.I.G.Adj ⟨m, hm⟩ u ∧ u ∉ X) := by
    intro s u
    have hX : u ∉ X ↔ degSf cx Δ' u.val ≤ d := by
      rw [degSf_eq]; simp [X, ListBootstrap.ZD.V0d]
    have hmu := adjf_fin cx ⟨m, hm⟩ u
    simp only [Fin.val_mk] at hmu
    unfold gdf keptf ind01 lef
    rw [dif_pos s.isLt, adjf_fin, hmu]
    have e : (⟨s.val, s.isLt⟩ : Fin cx.I.n) = s := rfl
    rw [e]
    by_cases h4 : u ∈ X
    · have h4' : ¬ degSf cx Δ' u.val ≤ d := fun h => (hX.2 h) h4
      by_cases h1 : s ∈ KS cx Δ' d <;> by_cases h2 : cx.I.G.Adj s u <;>
        by_cases h3 : cx.I.G.Adj ⟨m, hm⟩ u <;> simp [h1, h2, h3, h4, h4']
    · have h4' : degSf cx Δ' u.val ≤ d := hX.1 h4
      by_cases h1 : s ∈ KS cx Δ' d <;> by_cases h2 : cx.I.G.Adj s u <;>
        by_cases h3 : cx.I.G.Adj ⟨m, hm⟩ u <;> simp [h1, h2, h3, h4, h4']
  unfold keptf inSf ind01
  rw [dif_pos hm, dif_pos hm]
  by_cases hk : (⟨m, hm⟩ : Fin cx.I.n) ∈ KS cx Δ' d
  · obtain ⟨hS, hall⟩ := key.1 hk
    rw [if_pos hk, if_pos hS, if_pos, mul_one]
    intro s hs u hu
    have hsn : s < cx.I.n := by omega
    rw [show s = (⟨s, hsn⟩ : Fin cx.I.n).val from rfl, show u = (⟨u, hu⟩ : Fin cx.I.n).val from rfl, hgd]
    rintro ⟨hsK, ha1, ha2, hux⟩
    exact Finset.disjoint_left.1 (hall ⟨s, hsn⟩ hs hsK)
      (Finset.mem_sdiff.2 ⟨by simp [ListBootstrap.ZD.nbr, ha1], hux⟩)
      (Finset.mem_sdiff.2 ⟨by simp [ListBootstrap.ZD.nbr, ha2], hux⟩)
  · rw [if_neg hk]
    by_cases hS : (⟨m, hm⟩ : Fin cx.I.n) ∈ SS cx Δ'
    · rw [if_pos hS, if_neg, mul_zero]
      intro hall; apply hk; refine key.2 ⟨hS, fun s hs hsK => ?_⟩
      rw [Finset.disjoint_left]; intro u hu1 hu2
      have := (hgd s u).1 (hall s.val hs u.val u.isLt)
      simp only [Finset.mem_sdiff, ListBootstrap.ZD.nbr, Finset.mem_filter, Finset.mem_univ, true_and] at hu1 hu2
      exact this ⟨hsK, hu1.1, hu2.1, hu1.2⟩
    · rw [if_neg hS, zero_mul]

def SGD (cx : Cx) (a : ℕ) : Prop := (39 ≤ a ∧ a ≤ 44) ∨ Sl cx 6 a

theorem SGD_wr (cx : Cx) (a : ℕ) (h : SGD cx a) : Wr cx a := by
  rcases h with h | h; · unfold Wr; omega
  · exact Sl_wr cx h

theorem gdis_ht (cx : Cx) (Δ' d : ℕ) (hR : RoomA cx) (σ0 : ℕ → ℤ) (hB0 : Base cx σ0)
    (h38 : σ0 38 = d) (hinS : Arr cx 3 cx.I.n (inSf cx Δ') σ0)
    (hdS : Arr cx 4 cx.I.n (degSf cx Δ') σ0) :
    SHT cx.W GDIS (· = σ0)
      (fun σ => (Fr σ0 (SGD cx) σ ∧ Arr cx 6 cx.I.n (keptf cx Δ' d) σ) ∧ σ 39 = cx.I.n)
      (forCost cx.I.n 1 (9 + forCost cx.I.n 1 (forCost cx.I.n 1 69) + 9)) := by
  unfold RoomA at hR
  have hZ := cx.Z_eq; have hnL := cx.n_le_L
  refine (fill_ht (r := 40) (TB := 9 + forCost cx.I.n 1 (forCost cx.I.n 1 69)) cx.I.n
    (fun σ => Fr σ0 (SGD cx) σ) (keptf cx Δ' d) (by norm_num) (by norm_num)
    (by norm_num) (by simp [Ex.depth]) (by omega) hnL (by unfold Cx.ar; omega)
    (fun σ z h => h.upd (Or.inl (by omega)) z)
    (fun σ z k hk h => h.upd (Or.inr (Sl_ar cx (by omega))) z)
    (fun σ h => h.base hB0 (SGD_wr cx)) ?_ ?_).mono (by rintro σ rfl; exact Fr.rfl')
      (fun _ h => h) (by simp [AR, Ex.size])
  · intro σ h
    have h21 := (h.base hB0 (SGD_wr cx)).h21
    exact ⟨by norm_num [Ex.ok], by simp [Ex.eval, h21]⟩
  · intro m hm
    have hrd : ∀ σ, Fr σ0 (SGD cx) σ → σ 38 = d := fun σ hF =>
      (hF 38 (by unfold SGD Sl Cx.ar; omega)).trans h38
    let P : (ℕ → ℤ) → Prop := fun σ => (Fr σ0 (SGD cx) σ ∧ Arr cx 6 m (keptf cx Δ' d) σ) ∧ σ 39 = m
    have hPu : ∀ σ (z : ℤ) a, 39 < a → a ≤ 44 → P σ → P (Function.update σ a z) :=
      fun σ z a h1 h2 ⟨⟨hF, hA⟩, h39⟩ => ⟨⟨hF.upd (Or.inl (by omega)) z,
        hA.upd (fun k hk => by unfold Cx.ar; omega) z⟩, by rw [upd_ne (by omega)]; exact h39⟩
    let accS : ℕ → ℤ := fun s => inSf cx Δ' m *
      ∏ s' ∈ Finset.range s, ∏ u ∈ Finset.range cx.I.n, gdf cx Δ' d m s' u
    have accS01 : ∀ s, B01 (accS s) := fun s => by
      show B01 (inSf cx Δ' m * _)
      refine B01.mul (ind01_01 _ m) ?_
      rw [prod_01 _ (fun s' _ => by rw [prod_01 _ (fun u _ => gdf_01 _ _ _ _ _ _)]; exact B01.ite _)]
      exact B01.ite _
    have s1 : SHT cx.W (.asg 40 (RA 3 39)) P (fun σ => P σ ∧ σ 40 = accS 0) 9 := by
      apply (SHT.asgV (by simp [RA_depth]) _).cost_le (by simp [RA, AR, Ex.size])
      intro σ hP
      have hB := hP.1.1.base hB0 (SGD_wr cx)
      exact ⟨by norm_num, inSf cx Δ' m, EV_RA hB (by norm_num) hP.2 (by unfold Cx.ar; omega)
        ((hP.1.1 _ (by unfold SGD Sl Cx.ar; omega)).trans (hinS m hm)),
        hPu σ _ 40 (by norm_num) (by norm_num) hP, by simp [accS]⟩
    have s2 := foldS_ht (W := cx.W) (i := 41) (r := 40) (hi := .v 39) (B := St.forL 42 (.v 21) GDU)
      (Tb := forCost cx.I.n 1 69) m P accS (by norm_num) (by norm_num) (by simp [Ex.depth]) (by omega)
      (fun σ z hP => hPu σ z 41 (by norm_num) (by norm_num) hP)
      (fun σ ⟨_, h39⟩ => ⟨by norm_num [Ex.ok], by simp [Ex.eval, h39]⟩) (by
        intro s hs
        let P2 : (ℕ → ℤ) → Prop := fun σ => P σ ∧ σ 41 = s
        let accU : ℕ → ℤ := fun u => accS s * ∏ u' ∈ Finset.range u, gdf cx Δ' d m s u'
        have hP2u : ∀ σ (z : ℤ) a, 41 < a → a ≤ 44 → P2 σ → P2 (Function.update σ a z) :=
          fun σ z a h1 h2 ⟨hP, h41⟩ => ⟨hPu σ z a (by omega) h2 hP, by rw [upd_ne (by omega)]; exact h41⟩
        have := foldS_ht (W := cx.W) (i := 42) (r := 40) (hi := .v 21) (B := GDU)
          (Tb := 69) cx.I.n P2 accU (by norm_num) (by norm_num) (by simp [Ex.depth]) (by omega)
          (fun σ z hP => hP2u σ z 42 (by norm_num) (by norm_num) hP)
          (fun σ ⟨⟨⟨hF, _⟩, _⟩, _⟩ => ⟨by norm_num [Ex.ok], by
            simp [Ex.eval, (hF.base hB0 (SGD_wr cx)).h21]⟩) (by
            intro u hu
            apply SHT.pin; rintro σ1 ⟨⟨⟨⟨⟨hF, hA⟩, h39⟩, h41⟩, h40⟩, h42⟩
            have hB := hF.base hB0 (SGD_wr cx)
            have hacc : B01 (accU u) := by
              show B01 (accS s * _)
              exact B01.mul (accS01 s) (by rw [prod_01 _ (fun u' _ => gdf_01 _ _ _ _ _ _)]; exact B01.ite _)
            have eS : EV cx.W σ1 (RA 4 42) (degSf cx Δ' u) :=
              EV_RA hB (by norm_num) h42 (by unfold Cx.ar; omega)
                ((hF _ (by unfold SGD Sl Cx.ar; omega)).trans (hdS u hu))

            have t1 : SHT cx.W (.ite (RA 4 42) (.v 38) (.asg 43 (.c 1)) (.asg 43 (.c 0))) (· = σ1)
                (fun σ => σ = Function.update σ1 43 (lef cx Δ' d u)) 23 := by
              refine (SHT.ite (T1 := 2) (T2 := 2) (by simp [RA_depth]) (by simp [Ex.depth])
                (by rintro σ rfl; exact ⟨eS.1, by norm_num [Ex.ok]⟩) ?_ ?_).cost_le (by simp [RA, AR, Ex.size])
              · apply SHT.asgV (by simp [Ex.depth]); rintro σ ⟨rfl, hle⟩
                rw [eS.2] at hle; simp only [Ex.eval, hrd _ hF] at hle
                exact ⟨by norm_num, 1, EV.c1 (by omega), by unfold lef; rw [if_pos (by exact_mod_cast hle)]⟩
              · apply SHT.asgV (by simp [Ex.depth]); rintro σ ⟨rfl, hle⟩
                rw [eS.2] at hle; simp only [Ex.eval, hrd _ hF] at hle
                exact ⟨by norm_num, 0, EV.c0, by unfold lef; rw [if_neg (by exact_mod_cast hle)]⟩
            obtain ⟨σ2, hσ2⟩ : ∃ σ2, σ2 = Function.update σ1 43 (lef cx Δ' d u) := ⟨_, rfl⟩
            rw [← hσ2] at t1
            have hF2 : Fr σ0 (SGD cx) σ2 := hσ2 ▸ hF.upd (Or.inl (by omega)) _
            have hB2 := hF2.base hB0 (SGD_wr cx)
            have r39 : σ2 39 = m := by rw [hσ2, upd_ne (by omega)]; exact h39
            have r41 : σ2 41 = s := by rw [hσ2, upd_ne (by omega)]; exact h41
            have r42 : σ2 42 = u := by rw [hσ2, upd_ne (by omega)]; exact h42
            have hsm : s < m := hs
            have ek : EV cx.W σ2 (RA 6 41) (keptf cx Δ' d s) :=
              EV_RA hB2 (by norm_num) r41 (by unfold Cx.ar; omega)
                ((show σ2 (cx.ar 6 s) = σ1 (cx.ar 6 s) by
                  rw [hσ2]; exact upd_ne (by unfold Cx.ar; omega)).trans (hA s hsm))
            have ea1 : EV cx.W σ2 (ADJ 41 42) (adjf cx s u) :=
              (EV_ADJ hB2 41 42 s u ⟨by norm_num, by norm_num⟩ r41 r42 (by omega) hu (by omega)).eq
                (by unfold adjf; split_ifs <;> simp)
            have ea2 : EV cx.W σ2 (ADJ 39 42) (adjf cx m u) :=
              (EV_ADJ hB2 39 42 m u ⟨by norm_num, by norm_num⟩ r39 r42 hm hu (by omega)).eq
                (by unfold adjf; split_ifs <;> simp)
            have b1 : B01 (adjf cx s u * adjf cx m u) := B01.mul (B01.ite _) (B01.ite _)
            have b2 : B01 (keptf cx Δ' d s * (adjf cx s u * adjf cx m u)) := B01.mul (ind01_01 _ s) b1
            have t2 : SHT cx.W (.asg 44 (.mul (RA 6 41) (.mul (ADJ 41 42) (ADJ 39 42)))) (· = σ2)
                (fun σ => σ = Function.update σ2 44 (keptf cx Δ' d s * (adjf cx s u * adjf cx m u))) 31 := by
              apply (SHT.asgV (by simp [Ex.depth, RA_depth, ADJ_depth]) _).cost_le (by simp [RA, AR, ADJ, Ex.size])
              intro σ hσ; rw [hσ]
              exact ⟨by norm_num, _, EV.mul ek (EV.mul ea1 ea2 (b1.nab (by omega))) (b2.nab (by omega)), rfl⟩
            obtain ⟨σ3, hσ3⟩ : ∃ σ3, σ3 = Function.update σ2 44 (keptf cx Δ' d s * (adjf cx s u * adjf cx m u)) :=
              ⟨_, rfl⟩
            rw [← hσ3] at t2
            have hF3 : Fr σ0 (SGD cx) σ3 := hσ3 ▸ hF2.upd (Or.inl (by omega)) _
            have r40 : σ3 40 = accU u := by
              rw [hσ3, hσ2, upd_ne (by omega), upd_ne (by omega)]; exact h40
            have r43 : σ3 43 = lef cx Δ' d u := by rw [hσ3, hσ2, upd_ne (by omega)]; exact Function.update_self _ _ _
            have r44 : σ3 44 = keptf cx Δ' d s * (adjf cx s u * adjf cx m u) := by
              rw [hσ3]; exact Function.update_self _ _ _
            have hA3 : Arr cx 6 m (keptf cx Δ' d) σ3 := by
              rw [hσ3, hσ2]; exact (hA.upd (fun k hk => by unfold Cx.ar; omega) _).upd (fun k hk => by unfold Cx.ar; omega) _
            have q39 : σ3 39 = m := by rw [hσ3, upd_ne (by omega)]; exact r39
            have q41 : σ3 41 = s := by rw [hσ3, upd_ne (by omega)]; exact r41
            have q42 : σ3 42 = u := by rw [hσ3, upd_ne (by omega)]; exact r42
            have b3 : B01 (lef cx Δ' d u) := B01.ite _
            have t3 : SHT cx.W (.asg 40 (.mul (.v 40) (.sub (.c 1) (.mul (.v 44) (.v 43))))) (· = σ3)
                (fun σ => (((P2 σ ∧ σ 40 = accU (u + 1)) ∧ σ 42 = u))) 8 := by
              apply SHT.asgV (by simp [Ex.depth])
              intro σ hσ; rw [hσ]
              have e1 := EV.mul (EV.v (W := cx.W) (σ := σ3) (by norm_num) r44) (EV.v (by norm_num) r43)
                ((b2.mul b3).nab (by omega))
              have e2 := EV.sub (EV.c1 (W := cx.W) (σ := σ3) (by omega)) e1 ((b2.mul b3).one_sub.nab (by omega))
              have e3 := EV.mul (EV.v (by norm_num) r40) e2 ((hacc.mul (b2.mul b3).one_sub).nab (by omega))
              refine ⟨by norm_num, _, e3, ⟨⟨⟨⟨hF3.upd (Or.inl (by omega)) _, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
              · exact hA3.upd (fun k hk => by unfold Cx.ar; omega) _
              · rw [upd_ne (by omega)]; exact q39
              · rw [upd_ne (by omega)]; exact q41
              · rw [Function.update_self]; simp only [accU, Finset.prod_range_succ, gdf]; ring
              · rw [upd_ne (by omega)]; exact q42
            exact (SHT.seq t1 (SHT.seq t2 t3)).cost_le (by norm_num))
        refine (this.mono (fun σ ⟨⟨hP, h40⟩, h41⟩ => ⟨⟨hP, h41⟩, by simpa [accU] using h40⟩) ?_ le_rfl)
        rintro σ ⟨⟨⟨hP, h41⟩, h40⟩, _⟩
        exact ⟨⟨hP, by rw [h40]; simp only [accU, accS, Finset.prod_range_succ]; ring⟩, h41⟩)
    refine (SHT.seq s1 (s2.mono (fun σ h => h) ?_ le_rfl)).cost_le ?_
    · rintro σ ⟨⟨⟨⟨hF, hA⟩, h39⟩, h40⟩, _⟩
      exact ⟨⟨hF, hA, h40.trans (keptf_rec cx Δ' d m hm).symm⟩, h39⟩
    · have : forCost m 1 (forCost cx.I.n 1 69) ≤ forCost cx.I.n 1 (forCost cx.I.n 1 69) :=
        forCost_monoN' hm.le
      simp [Ex.size]; omega

end KColoringFaster.ZB
end

section
open Classical

namespace KColoringFaster.ZB
open KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc KColoringFaster.RAM

noncomputable def cntKf (cx : Cx) (Δ' d : ℕ) : ℤ := ∑ v ∈ Finset.range cx.I.n, keptf cx Δ' d v
noncomputable def cntVf (cx : Cx) (Δ' d : ℕ) : ℤ := ∑ v ∈ Finset.range cx.I.n, (1 - lef cx Δ' d v)
noncomputable def scoref (cx : Cx) (Δ' C d : ℕ) : ℤ := cntKf cx Δ' d - C * cntVf cx Δ' d

def bestRec (sc : ℕ → ℤ) (init : ℤ) : ℕ → ℤ × ℕ
  | 0 => (init, 1)
  | k + 1 => if sc (k + 1) ≤ (bestRec sc init k).1 then bestRec sc init k else (sc (k + 1), k + 1)

theorem bestRec_succ (sc : ℕ → ℤ) (init : ℤ) (k : ℕ) : bestRec sc init (k + 1) =
    if sc (k + 1) ≤ (bestRec sc init k).1 then bestRec sc init k else (sc (k + 1), k + 1) := rfl

theorem bestRec_spec (sc : ℕ → ℤ) (init : ℤ) (h : ∀ d, init < sc d) :
    ∀ k, 1 ≤ k → 1 ≤ (bestRec sc init k).2 ∧ (bestRec sc init k).2 ≤ k ∧
      (bestRec sc init k).1 = sc (bestRec sc init k).2 ∧
      ∀ d, 1 ≤ d → d ≤ k → sc d ≤ (bestRec sc init k).1
  | 0, h0 => absurd h0 (by omega)
  | k + 1, _ => by
    rw [bestRec_succ]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have h1 : ¬ sc (0 + 1) ≤ (bestRec sc init 0).1 := not_le.2 (h _)
      rw [if_neg h1]
      refine ⟨le_rfl, le_rfl, rfl, fun d h1 h2 => ?_⟩
      obtain rfl : d = 1 := by omega
      exact le_rfl
    · obtain ⟨i1, i2, i3, i4⟩ := bestRec_spec sc init h k hk
      split_ifs with hc
      · refine ⟨i1, by omega, i3, fun d h1 h2 => ?_⟩
        rcases Nat.lt_or_ge d (k + 1) with h2' | h2'
        · exact i4 d h1 (by omega)
        · obtain rfl : d = k + 1 := by omega
          exact hc
      · refine ⟨by omega, le_rfl, rfl, fun d h1 h2 => ?_⟩
        rcases Nat.lt_or_ge d (k + 1) with h2' | h2'
        · exact (i4 d h1 (by omega)).trans (le_of_lt (not_le.1 hc))
        · obtain rfl : d = k + 1 := by omega
          exact le_rfl

theorem keptf_01 (cx : Cx) (Δ' d v : ℕ) : B01 (keptf cx Δ' d v) := ind01_01 _ v
theorem lef_01 (cx : Cx) (Δ' d v : ℕ) : B01 (lef cx Δ' d v) := B01.ite _

theorem cnt_bounds (cx : Cx) (Δ' d : ℕ) : 0 ≤ cntKf cx Δ' d ∧ cntKf cx Δ' d ≤ cx.I.n ∧
    0 ≤ cntVf cx Δ' d ∧ cntVf cx Δ' d ≤ cx.I.n := by
  have h1 := sum_01_le (fun v => keptf cx Δ' d v) (fun v _ => keptf_01 cx Δ' d v) cx.I.n le_rfl
  have h2 := sum_01_le (fun v => 1 - lef cx Δ' d v) (fun v _ => (lef_01 cx Δ' d v).one_sub) cx.I.n le_rfl
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

def SBst (cx : Cx) (a : ℕ) : Prop := a = 26 ∨ (35 ≤ a ∧ a ≤ 51) ∨ Sl cx 6 a

theorem SBst_wr (cx : Cx) (a : ℕ) (h : SBst cx a) : Wr cx a := by
  rcases h with h | h | h
  · unfold Wr; omega
  · unfold Wr; omega
  · exact Sl_wr cx h

noncomputable def GDISc (n : ℕ) : ℕ := forCost n 1 (9 + forCost n 1 (forCost n 1 69) + 9)
noncomputable def BESTBc (n : ℕ) : ℕ :=
  4 + (GDISc n + (2 + forCost n 1 11 + (2 + forCost n 1 16 + (6 + 8))))

theorem best_ht (cx : Cx) (Δ' C D : ℕ) (hRm : Room cx C D) (σ0 : ℕ → ℤ) (hB0 : Base cx σ0)
    (hinS : Arr cx 3 cx.I.n (inSf cx Δ') σ0) (hdS : Arr cx 4 cx.I.n (degSf cx Δ') σ0) :
    SHT cx.W (BEST C D) (· = σ0)
      (fun σ => Fr σ0 (SBst cx) σ ∧
        σ 26 = ((bestRec (scoref cx Δ' C) (-(C * cx.I.n : ℤ) - 1) D).2 : ℤ))
      (2 + 6 + forCost D 1 (BESTBc cx.I.n)) := by
  have hR := hRm.roomA
  have hlin := hRm.lin
  have hZ := cx.Z_eq; have hnL := cx.n_le_L
  unfold RoomA at hR
  have hCn : C * cx.I.n + cx.I.n + 1 < 2 ^ cx.W := by
    have : C * cx.I.n ≤ C * cx.L := Nat.mul_le_mul_left _ hnL
    have h2 : cx.L < 2 ^ (4 * cx.L ^ 2 + 64 * cx.L + 64) :=
      lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by nlinarith))
    unfold Room at hRm
    generalize 2 ^ (4 * cx.L ^ 2 + 64 * cx.L + 64) = X at h2 hRm
    nlinarith
  let bR := bestRec (scoref cx Δ' C) (-(C * cx.I.n : ℤ) - 1)
  have sa : SHT cx.W (.asg 26 (.c 1)) (· = σ0) (fun σ => σ = Function.update σ0 26 1) 2 := by
    apply SHT.asgV (by simp [Ex.depth])
    rintro σ rfl
    exact ⟨by norm_num, 1, EV.c1 (by omega), rfl⟩
  have sb : SHT cx.W (.asg 47 (.sub (.mul (.c (-(C : ℤ))) (.v 21)) (.c 1)))
      (fun σ => σ = Function.update σ0 26 1)
      (fun σ => Fr σ0 (SBst cx) σ ∧ σ 47 = (bR 0).1 ∧ σ 26 = (bR 0).2) 6 := by
    apply SHT.asgV (by simp [Ex.depth])
    rintro σ rfl
    have h21 : Function.update σ0 26 1 21 = cx.I.n := by rw [upd_ne (by omega)]; exact hB0.h21
    have e1 : EV cx.W (Function.update σ0 26 1) (.mul (.c (-(C : ℤ))) (.v 21)) (-(C : ℤ) * cx.I.n) :=
      EV.mul (EV.c (by simp; omega)) (EV.v (by norm_num) h21) (by
        rw [Int.natAbs_mul]; simp; omega)
    refine ⟨by norm_num, _, EV.sub e1 (EV.c1 (by omega)) (by
      rw [show -(C : ℤ) * cx.I.n - 1 = -((C * cx.I.n + 1 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_neg,
        Int.natAbs_natCast]; omega), ?_, ?_, ?_⟩
    · exact (Fr.rfl'.upd (Or.inl rfl) _).upd (Or.inr (Or.inl (by omega))) _
    · rw [Function.update_self]; simp only [bR, bestRec]; ring
    · rw [upd_ne (by omega), Function.update_self]; simp only [bR, bestRec]; norm_num
  simp only [BEST, St.seqs]
  refine (SHT.seq sa (SHT.seq sb ((SHT.forL D (fun k σ => Fr σ0 (SBst cx) σ ∧ σ 47 = (bR k).1 ∧ σ 26 = (bR k).2)
    (Tb := BESTBc cx.I.n) (by norm_num) (by simp [Ex.depth]) (by omega) ?_ ?_ ?_ ?_).mono
    (fun σ h => h) (fun σ h => ⟨h.1.1, h.1.2.2⟩) le_rfl))).cost_le (by simp only [Ex.size]; omega)
  · rintro σ ⟨hF, h47, h26⟩
    exact ⟨hF.upd (Or.inr (Or.inl (by omega))) _, by rw [upd_ne (by omega)]; exact h47,
      by rw [upd_ne (by omega)]; exact h26⟩
  · intro k σ _ _; exact ⟨by simp [Ex.ok]; omega, rfl⟩
  · rintro k σ z ⟨hF, h47, h26⟩
    exact ⟨hF.upd (Or.inr (Or.inl (by omega))) _, by rw [upd_ne (by omega)]; exact h47,
      by rw [upd_ne (by omega)]; exact h26⟩
  · intro k hk
    apply SHT.pin
    rintro σ1 ⟨⟨hF1, h47, h26⟩, h48⟩
    have hB1 := hF1.base hB0 (SBst_wr cx)

    have t1 : SHT cx.W (.asg 38 (.add (.v 48) (.c 1))) (· = σ1)
        (fun σ => σ = Function.update σ1 38 ((k + 1 : ℕ) : ℤ)) 4 := by
      apply SHT.asgV (by simp [Ex.depth]); rintro σ rfl
      exact ⟨by norm_num, _, (EV.add (EV.v (by norm_num) h48) (EV.c1 (by omega)) (by
        rw [show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]; omega)).eq
        (by push_cast; ring), rfl⟩
    obtain ⟨σ2, hσ2⟩ : ∃ σ2, σ2 = Function.update σ1 38 ((k + 1 : ℕ) : ℤ) := ⟨_, rfl⟩
    rw [← hσ2] at t1
    have hF2 : Fr σ0 (SBst cx) σ2 := hσ2 ▸ hF1.upd (Or.inr (Or.inl (by omega))) _
    have hB2 := hF2.base hB0 (SBst_wr cx)
    have rd : ∀ σ, Fr σ0 (SBst cx) σ → ∀ j i, (j = 3 ∨ j = 4) → i < cx.I.n → σ (cx.ar j i) = σ0 (cx.ar j i) :=
      fun σ hF j i hj hi => hF _ (by unfold SBst Sl Cx.ar; rcases hj with rfl | rfl <;> omega)
    have t2 := gdis_ht cx Δ' (k + 1) hRm.roomA σ2 hB2 (by rw [hσ2, Function.update_self])
      (fun i hi => (rd σ2 hF2 3 i (Or.inl rfl) hi).trans (hinS i hi))
      (fun i hi => (rd σ2 hF2 4 i (Or.inr rfl) hi).trans (hdS i hi))

    let Q : (ℕ → ℤ) → Prop := fun σ => Fr σ0 (SBst cx) σ ∧ Arr cx 6 cx.I.n (keptf cx Δ' (k + 1)) σ ∧
      σ 38 = ((k + 1 : ℕ) : ℤ) ∧ σ 47 = (bR k).1 ∧ σ 26 = (bR k).2 ∧ σ 48 = k
    have hQu : ∀ σ (z : ℤ) a, (35 ≤ a ∧ a ≤ 37) ∨ (49 ≤ a ∧ a ≤ 51) → Q σ → Q (Function.update σ a z) := by
      rintro σ z a ha ⟨hF, hA, r38, r47, r26, r48⟩
      exact ⟨hF.upd (Or.inr (Or.inl (by omega))) z, hA.upd (fun i hi => by unfold Cx.ar; omega) z,
        by rw [upd_ne (by omega)]; exact r38, by rw [upd_ne (by omega)]; exact r47,
        by rw [upd_ne (by omega)]; exact r26, by rw [upd_ne (by omega)]; exact r48⟩
    have t2' : SHT cx.W GDIS (· = σ2) Q (GDISc cx.I.n) := by
      refine t2.mono (fun σ h => h) ?_ le_rfl
      rintro σ ⟨⟨hF, hA⟩, _⟩
      have g : ∀ a, (a = 38 ∨ a = 47 ∨ a = 26 ∨ a = 48) → σ a = σ2 a :=
        fun a ha => hF a (by unfold SGD Sl Cx.ar; omega)
      refine ⟨hF2.trans (hF.mono (fun a ha => by
        rcases ha with h | h; · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr h))), hA, ?_, ?_, ?_, ?_⟩
      · rw [g 38 (by omega), hσ2, Function.update_self]
      · rw [g 47 (by omega), hσ2, upd_ne (by omega)]; exact h47
      · rw [g 26 (by omega), hσ2, upd_ne (by omega)]; exact h26
      · rw [g 48 (by omega), hσ2, upd_ne (by omega)]; exact h48

    have t3 : SHT cx.W CNTK Q (fun σ => Q σ ∧ σ 49 = cntKf cx Δ' (k + 1)) (2 + forCost cx.I.n 1 11) := by
      refine SHT.seq (R := fun σ => Q σ ∧ σ 49 = ∑ v ∈ Finset.range 0, keptf cx Δ' (k + 1) v)
        (SHT.asgV (by simp [Ex.depth]) (fun σ hQ =>
        ⟨by norm_num, 0, EV.c0, hQu σ 0 49 (Or.inr (by omega)) hQ, by simp⟩)) ?_
      have := fold_ht (W := cx.W) (i := 35) (r := 49) (hi := .v 21) (E := .add (.v 49) (RA 6 35))
        cx.I.n Q (fun j => ∑ v ∈ Finset.range j, keptf cx Δ' (k + 1) v) (by norm_num) (by norm_num)
        (by norm_num) (by simp [Ex.depth]) (by simp [Ex.depth, RA_depth]) (by omega)
        (fun σ z hQ => hQu σ z 35 (Or.inl (by omega)) hQ) (fun σ z hQ => hQu σ z 49 (Or.inr (by omega)) hQ)
        (fun σ hQ => ⟨by norm_num [Ex.ok], by simp [Ex.eval, (hQ.1.base hB0 (SBst_wr cx)).h21]⟩)
        (by
          intro j hj σ hQ h35 h49
          have hB := hQ.1.base hB0 (SBst_wr cx)
          have hb := sum_01_le (fun v => keptf cx Δ' (k + 1) v) (fun v _ => keptf_01 cx Δ' (k + 1) v) (j + 1) le_rfl
          rw [Finset.sum_range_succ] at hb ⊢
          exact EV.add (EV.v (by norm_num) h49) (EV_RA hB (by norm_num) h35 (by unfold Cx.ar; omega)
            (hQ.2.1 j hj)) (nabN (B := j + 1) hb.1 hb.2 (by omega)))
      refine (this.mono (fun σ ⟨hQ, h⟩ => ⟨hQ, by simpa using h⟩) (fun σ ⟨⟨hQ, h⟩, _⟩ => ⟨hQ, h⟩) ?_)
      simp [RA, AR, Ex.size]

    have t4 : SHT cx.W CNTV (fun σ => Q σ ∧ σ 49 = cntKf cx Δ' (k + 1))
        (fun σ => (Q σ ∧ σ 49 = cntKf cx Δ' (k + 1)) ∧ σ 50 = cntVf cx Δ' (k + 1))
        (2 + forCost cx.I.n 1 16) := by
      let Q2 : (ℕ → ℤ) → Prop := fun σ => Q σ ∧ σ 49 = cntKf cx Δ' (k + 1)
      have hQ2u : ∀ σ (z : ℤ) a, (35 ≤ a ∧ a ≤ 37) ∨ a = 50 ∨ a = 51 → Q2 σ → Q2 (Function.update σ a z) := by
        rintro σ z a ha ⟨hQ, h49⟩
        exact ⟨hQu σ z a (by omega) hQ, by rw [upd_ne (by omega)]; exact h49⟩
      refine SHT.seq (R := fun σ => Q2 σ ∧ σ 50 = ∑ v ∈ Finset.range 0, (1 - lef cx Δ' (k + 1) v))
        (SHT.asgV (by simp [Ex.depth]) (fun σ hQ =>
        ⟨by norm_num, 0, EV.c0, hQ2u σ 0 50 (by omega) hQ, by simp⟩)) ?_
      have := foldS_ht (W := cx.W) (i := 35) (r := 50) (hi := .v 21)
        (B := .ite (RA 4 35) (.v 38) .skip (.asg 50 (.add (.v 50) (.c 1)))) (Tb := 16)
        cx.I.n Q2 (fun j => ∑ v ∈ Finset.range j, (1 - lef cx Δ' (k + 1) v)) (by norm_num) (by norm_num)
        (by simp [Ex.depth]) (by omega) (fun σ z hQ => hQ2u σ z 35 (Or.inl (by omega)) hQ)
        (fun σ hQ => ⟨by norm_num [Ex.ok], by simp [Ex.eval, (hQ.1.1.base hB0 (SBst_wr cx)).h21]⟩)
        (by
          intro j hj
          apply SHT.pin; rintro σ ⟨⟨hQ, h50⟩, h35⟩
          have hB := hQ.1.1.base hB0 (SBst_wr cx)
          have eS : EV cx.W σ (RA 4 35) (degSf cx Δ' j) :=
            EV_RA hB (by norm_num) h35 (by unfold Cx.ar; omega)
              ((rd σ hQ.1.1 4 j (Or.inr rfl) hj).trans (hdS j hj))
          have hb := sum_01_le (fun v => 1 - lef cx Δ' (k + 1) v) (fun v _ => (lef_01 cx Δ' (k + 1) v).one_sub)
            (j + 1) le_rfl
          rw [Finset.sum_range_succ] at hb
          refine (SHT.ite (T1 := 0) (T2 := 4) (by simp [RA_depth]) (by simp [Ex.depth])
            (by rintro σ' rfl; exact ⟨eS.1, by norm_num [Ex.ok]⟩) ?_ ?_).cost_le (by simp [RA, AR, Ex.size])
          · refine (SHT.skip _).mono ?_ (fun _ h => h) le_rfl
            rintro σ' ⟨rfl, hle⟩
            rw [eS.2] at hle; simp only [Ex.eval, hQ.1.2.2.1] at hle
            refine ⟨⟨hQ, ?_⟩, h35⟩
            rw [h50, Finset.sum_range_succ]; unfold lef; rw [if_pos (by exact_mod_cast hle)]; ring
          · apply SHT.asgV (by simp [Ex.depth]); rintro σ' ⟨rfl, hle⟩
            rw [eS.2] at hle; simp only [Ex.eval, hQ.1.2.2.1] at hle
            have hv : (1 - lef cx Δ' (k + 1) j) = 1 := by unfold lef; rw [if_neg (by exact_mod_cast hle)]; ring
            refine ⟨by norm_num, _, EV.add (EV.v (by norm_num) h50) (EV.c1 (by omega)) (by
              rw [hv] at hb; exact nabN (B := j + 1) hb.1 hb.2 (by omega)),
              ⟨hQ2u σ' _ 50 (by omega) hQ, ?_⟩, by rw [upd_ne (by omega)]; exact h35⟩
            rw [Function.update_self, Finset.sum_range_succ, hv])
      exact this.mono (fun σ ⟨hQ, h⟩ => ⟨hQ, by simpa using h⟩) (fun σ ⟨⟨hQ, h⟩, _⟩ => ⟨hQ, h⟩) le_rfl

    have hcb := cnt_bounds cx Δ' (k + 1)
    have t5 : SHT cx.W (.seq (.asg 51 (.sub (.v 49) (.mul (.c C) (.v 50))))
        (.ite (.v 51) (.v 47) .skip (.seq (.asg 47 (.v 51)) (.asg 26 (.v 38)))))
        (fun σ => (Q σ ∧ σ 49 = cntKf cx Δ' (k + 1)) ∧ σ 50 = cntVf cx Δ' (k + 1))
        (fun σ => (Fr σ0 (SBst cx) σ ∧ σ 47 = (bR (k + 1)).1 ∧ σ 26 = (bR (k + 1)).2) ∧ σ 48 = k)
        (6 + 8) := by
      refine SHT.seq (R := fun σ => Q σ ∧ σ 51 = scoref cx Δ' C (k + 1)) (SHT.asgV (by simp [Ex.depth]) ?_) ?_
      · rintro σ ⟨⟨hQ, h49⟩, h50⟩
        have e1 : EV cx.W σ (.mul (.c C) (.v 50)) (C * cntVf cx Δ' (k + 1)) :=
          EV.mul (EV.cN (by omega)) (EV.v (by norm_num) h50) (by
            apply nabN (B := C * cx.I.n) (by have := hcb.2.2.1; positivity) (by
              push_cast; exact mul_le_mul_of_nonneg_left hcb.2.2.2 (by positivity)) (by omega))
        exact ⟨by norm_num, scoref cx Δ' C (k + 1), EV.sub (EV.v (by norm_num) h49) e1 (by
          apply nabZ (B := C * cx.I.n + cx.I.n)
          · have : (C : ℤ) * cntVf cx Δ' (k + 1) ≤ C * cx.I.n := mul_le_mul_of_nonneg_left hcb.2.2.2 (by positivity)
            push_cast; linarith [hcb.1]
          · have : 0 ≤ (C : ℤ) * cntVf cx Δ' (k + 1) := by have := hcb.2.2.1; positivity
            have : (0 : ℤ) ≤ C * cx.I.n := by positivity
            push_cast; linarith [hcb.2.1]
          · omega), hQu σ _ 51 (Or.inr (by omega)) hQ, Function.update_self _ _ _⟩
      · apply SHT.pin; rintro σ ⟨⟨hF, hA, r38, r47, r26, r48⟩, r51⟩
        refine (SHT.ite (T1 := 0) (T2 := 4) (by simp [Ex.depth]) (by simp [Ex.depth])
          (by rintro σ' rfl; exact ⟨by norm_num [Ex.ok], by norm_num [Ex.ok]⟩) ?_ ?_).cost_le (by simp [Ex.size])
        · refine (SHT.skip _).mono ?_ (fun _ h => h) le_rfl
          rintro σ' ⟨rfl, hle⟩
          simp only [Ex.eval, r51, r47] at hle
          refine ⟨⟨hF, ?_, ?_⟩, r48⟩
          · show _ = (bestRec _ _ (k + 1)).1
            rw [bestRec_succ, if_pos hle]; exact r47
          · show _ = ((bestRec _ _ (k + 1)).2 : ℤ)
            rw [bestRec_succ, if_pos hle]; exact r26
        · refine SHT.seq (R := fun τ => τ = Function.update σ 47 (scoref cx Δ' C (k + 1)) ∧
              ¬ scoref cx Δ' C (k + 1) ≤ (bR k).1)
            (SHT.asgV (by simp [Ex.depth]) ?_) (SHT.asgV (by simp [Ex.depth]) ?_)
          · rintro σ' ⟨rfl, hle⟩
            simp only [Ex.eval, r51, r47] at hle
            exact ⟨by norm_num, _, EV.v (by norm_num) r51, rfl, hle⟩
          · rintro σ' ⟨rfl, hle⟩
            refine ⟨by norm_num, _, EV.v (by norm_num) (by rw [upd_ne (by omega)]), ?_, ?_⟩
            · refine ⟨((hF.upd (Or.inr (Or.inl (by omega))) _).upd (Or.inl rfl) _), ?_, ?_⟩
              · rw [upd_ne (by omega), Function.update_self]
                show _ = (bestRec _ _ (k + 1)).1
                rw [bestRec_succ, if_neg hle]
              · rw [Function.update_self]
                show _ = ((bestRec _ _ (k + 1)).2 : ℤ)
                rw [bestRec_succ, if_neg hle]; exact r38
            · rw [upd_ne (by omega), upd_ne (by omega)]; exact r48
    refine (SHT.seq t1 (SHT.seq t2' (SHT.seq t3 (SHT.seq t4 t5)))).cost_le (by simp [BESTBc])

def SFin (cx : Cx) (a : ℕ) : Prop := (35 ≤ a ∧ a ≤ 44) ∨ Sl cx 6 a ∨ Sl cx 5 a

theorem SFin_wr (cx : Cx) (a : ℕ) (h : SFin cx a) : Wr cx a := by
  rcases h with h | h | h
  · unfold Wr; omega
  · exact Sl_wr cx h
  · exact Sl_wr cx h

noncomputable def clsf (cx : Cx) (Δ' d v : ℕ) : ℤ := if degSf cx Δ' v ≤ d then keptf cx Δ' d v else 2

noncomputable def FINALc (n : ℕ) : ℕ := 2 + (GDISc n + forCost n 1 (41 + 9))

theorem final_ht (cx : Cx) (Δ' d : ℕ) (hRA : RoomA cx) (σ0 : ℕ → ℤ) (hB0 : Base cx σ0)
    (h26 : σ0 26 = d) (hinS : Arr cx 3 cx.I.n (inSf cx Δ') σ0)
    (hdS : Arr cx 4 cx.I.n (degSf cx Δ') σ0) :
    SHT cx.W FINAL (· = σ0)
      (fun σ => Fr σ0 (SFin cx) σ ∧ Arr cx 6 cx.I.n (keptf cx Δ' d) σ ∧ Arr cx 5 cx.I.n (clsf cx Δ' d) σ)
      (FINALc cx.I.n) := by
  have hZ := cx.Z_eq; have hnL := cx.n_le_L
  have hR := hRA
  unfold RoomA at hR
  simp only [FINAL, St.seqs]
  have t1 : SHT cx.W (.asg 38 (.v 26)) (· = σ0) (fun σ => σ = Function.update σ0 38 (d : ℤ)) 2 := by
    apply SHT.asgV (by simp [Ex.depth]); rintro σ rfl
    exact ⟨by norm_num, _, EV.v (by norm_num) h26, rfl⟩
  obtain ⟨σ1, hσ1⟩ : ∃ σ1, σ1 = Function.update σ0 38 (d : ℤ) := ⟨_, rfl⟩
  rw [← hσ1] at t1
  have hF1 : Fr σ0 (SFin cx) σ1 := hσ1 ▸ Fr.rfl'.upd (Or.inl (by omega)) _
  have hB1 := hF1.base hB0 (SFin_wr cx)
  have hrd : ∀ j i, (j = 3 ∨ j = 4) → i < cx.I.n → σ1 (cx.ar j i) = σ0 (cx.ar j i) :=
    fun j i hj hi => hF1 _ (by unfold SFin Sl Cx.ar; rcases hj with rfl | rfl <;> omega)
  have t2 := gdis_ht cx Δ' d hRA σ1 hB1 (by rw [hσ1, Function.update_self])
    (fun i hi => (hrd 3 i (Or.inl rfl) hi).trans (hinS i hi))
    (fun i hi => (hrd 4 i (Or.inr rfl) hi).trans (hdS i hi))
  let Q : (ℕ → ℤ) → Prop := fun σ => Fr σ0 (SFin cx) σ ∧ Arr cx 6 cx.I.n (keptf cx Δ' d) σ ∧ σ 38 = d
  have t2' : SHT cx.W GDIS (· = σ1) Q (GDISc cx.I.n) := by
    refine t2.mono (fun σ h => h) ?_ le_rfl
    rintro σ ⟨⟨hF, hA⟩, _⟩
    refine ⟨hF1.trans (hF.mono (fun a ha => by
      rcases ha with h | h
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl h))), hA, ?_⟩
    rw [hF 38 (by unfold SGD Sl Cx.ar; omega), hσ1, Function.update_self]
  have t3 := fill_ht (cx := cx) (i := 35) (r := 40) (j := 5) (Hi := .v 21) (B := CLSI) (TB := 41)
    cx.I.n Q (clsf cx Δ' d) (by norm_num) (by norm_num) (by norm_num) (by simp [Ex.depth]) (by omega) hnL
    (by unfold Cx.ar; omega)
    (fun σ z hQ => ⟨hQ.1.upd (Or.inl (by omega)) _, hQ.2.1.upd (fun i hi => by unfold Cx.ar; omega) _,
      by rw [upd_ne (by omega)]; exact hQ.2.2⟩)
    (fun σ z k hk hQ => ⟨hQ.1.upd (Or.inr (Or.inr (Sl_ar cx (by omega)))) _,
      hQ.2.1.upd (fun i hi => by unfold Cx.ar; omega) _, by rw [upd_ne (by unfold Cx.ar; omega)]; exact hQ.2.2⟩)
    (fun σ hQ => hQ.1.base hB0 (SFin_wr cx))
    (fun σ hQ => ⟨by norm_num [Ex.ok], by simp [Ex.eval, (hQ.1.base hB0 (SFin_wr cx)).h21]⟩)
    (by
      intro v hv
      apply SHT.pin; rintro σ ⟨⟨hQ, hA5⟩, h35⟩
      have hB := hQ.1.base hB0 (SFin_wr cx)
      have eS : EV cx.W σ (RA 4 35) (degSf cx Δ' v) :=
        EV_RA hB (by norm_num) h35 (by unfold Cx.ar; omega)
          ((hQ.1 _ (by unfold SFin Sl Cx.ar; omega)).trans (hdS v hv))
      have eK : EV cx.W σ (RA 6 35) (keptf cx Δ' d v) :=
        EV_RA hB (by norm_num) h35 (by unfold Cx.ar; omega) (hQ.2.1 v hv)
      have post : ∀ z : ℤ, z = clsf cx Δ' d v →
          ((Q (Function.update σ 40 z) ∧ Arr cx 5 v (clsf cx Δ' d) (Function.update σ 40 z) ∧
            Function.update σ 40 z 40 = clsf cx Δ' d v) ∧ Function.update σ 40 z 35 = v) := by
        rintro z rfl
        exact ⟨⟨⟨hQ.1.upd (Or.inl (by omega)) _, hQ.2.1.upd (fun i hi => by unfold Cx.ar; omega) _,
          by rw [upd_ne (by omega)]; exact hQ.2.2⟩, hA5.upd (fun i hi => by unfold Cx.ar; omega) _,
          Function.update_self _ _ _⟩, by rw [upd_ne (by omega)]; exact h35⟩
      have h38 : σ 38 = d := hQ.2.2
      refine (SHT.ite (T1 := 28) (T2 := 2) (by simp [RA_depth]) (by simp [Ex.depth])
        (by rintro σ' rfl; exact ⟨eS.1, by norm_num [Ex.ok]⟩) ?_ ?_).cost_le (by simp [RA, AR, Ex.size])
      · refine (SHT.ifEq (T1 := 2) (T2 := 2) (by simp [RA_depth]) (by simp [Ex.depth])
          (by rintro σ' ⟨rfl, _⟩; exact ⟨eK.1, (EV.c1 (W := cx.W) (by omega)).1⟩) ?_ ?_).cost_le (by simp [RA, AR, Ex.size])
        · apply SHT.asgV (by simp [Ex.depth]); rintro σ' ⟨⟨rfl, hle⟩, heq⟩
          refine ⟨by norm_num, 1, EV.c1 (by omega), post 1 ?_⟩
          rw [eS.2] at hle; rw [eK.2] at heq; simp only [Ex.eval] at hle heq; rw [h38] at hle
          unfold clsf; rw [if_pos (by exact_mod_cast hle)]; exact heq.symm
        · apply SHT.asgV (by simp [Ex.depth]); rintro σ' ⟨⟨rfl, hle⟩, hne⟩
          refine ⟨by norm_num, 0, EV.c0, post 0 ?_⟩
          rw [eS.2] at hle; rw [eK.2] at hne; simp only [Ex.eval] at hle hne; rw [h38] at hle
          unfold clsf; rw [if_pos (by exact_mod_cast hle)]
          rcases keptf_01 cx Δ' d v with h | h
          · exact h.symm
          · exact absurd h hne
      · apply SHT.asgV (by simp [Ex.depth]); rintro σ' ⟨rfl, hle⟩
        refine ⟨by norm_num, 2, EV.c (by rw [show (2:ℤ).natAbs = 2 from rfl]; omega), post 2 ?_⟩
        rw [eS.2] at hle; simp only [Ex.eval] at hle; rw [h38] at hle
        unfold clsf; rw [if_neg (by exact_mod_cast hle)])
  exact (SHT.seq t1 (SHT.seq t2' (t3.mono (fun σ h => h) (fun σ ⟨⟨hQ, hA⟩, _⟩ => ⟨hQ.1, hQ.2.1, hA⟩)
    le_rfl))).cost_le (by simp [FINALc, AR, Ex.size])

end KColoringFaster.ZB
end

section
open Classical

namespace KColoringFaster.ZB
open KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc KColoringFaster.RAM KColoringFaster.TB

noncomputable def CS (cx : Cx) (Δ' d : ℕ) (c : ℤ) : Finset ℕ :=
  (Finset.range cx.I.n).filter (fun v => clsf cx Δ' d v = c)

theorem CS_sub (cx : Cx) (Δ' d : ℕ) (c : ℤ) : CS cx Δ' d c ⊆ Finset.range cx.I.n := Finset.filter_subset _ _

theorem atIn_lt (cx : Cx) (Δ' d : ℕ) (c : ℤ) {i : ℕ} (hi : i < (CS cx Δ' d c).card) :
    atIn (CS cx Δ' d c) i < cx.I.n :=
  Finset.mem_range.1 (CS_sub cx Δ' d c (atIn_spec hi).1)

theorem CS_card_le (cx : Cx) (Δ' d : ℕ) (c : ℤ) : (CS cx Δ' d c).card ≤ cx.I.n := by
  have := Finset.card_le_card (CS_sub cx Δ' d c); simpa using this

def SLst (cx : Cx) (j r : ℕ) (a : ℕ) : Prop := a = r ∨ a = 35 ∨ Sl cx j a

theorem list_ht (cx : Cx) (Δ' d : ℕ) (c : ℤ) (j r : ℕ) (hc : c.natAbs ≤ 2) (hj : j < 63) (hj5 : j ≠ 5)
    (hr : 23 ≤ r ∧ r < 64) (hr35 : r ≠ 35) (hRA : RoomA cx) (σ0 : ℕ → ℤ) (hB0 : Base cx σ0)
    (hcls : Arr cx 5 cx.I.n (clsf cx Δ' d) σ0) :
    SHT cx.W (LIST c j r) (· = σ0)
      (fun σ => Fr σ0 (SLst cx j r) σ ∧
        Arr cx j (CS cx Δ' d c).card (fun i => (atIn (CS cx Δ' d c) i : ℤ)) σ ∧
        σ r = (CS cx Δ' d c).card)
      (2 + forCost cx.I.n 1 35) := by
  have hZ := cx.Z_eq; have hnL := cx.n_le_L
  have hR := hRA; unfold RoomA at hR
  have hjL : j * cx.L ≤ 62 * cx.L := Nat.mul_le_mul_right _ (by omega)
  have hSw : ∀ a, SLst cx j r a → Wr cx a := fun a ha => by
    rcases ha with h | h | h
    · unfold Wr; omega
    · unfold Wr; omega
    · exact Sl_wr cx h
  set S := CS cx Δ' d c with hS
  let f : ℕ → ℤ := fun i => (atIn S i : ℤ)
  let Inv : ℕ → (ℕ → ℤ) → Prop := fun v σ => Fr σ0 (SLst cx j r) σ ∧ Arr cx j (posIn S v) f σ ∧
    σ r = posIn S v
  have hpos : ∀ v, posIn S v ≤ v := fun v => by
    unfold posIn
    calc (S.filter (· < v)).card ≤ (Finset.range v).card :=
          Finset.card_le_card (fun x hx => Finset.mem_range.2 (Finset.mem_filter.1 hx).2)
      _ = v := Finset.card_range v
  refine SHT.seq (R := fun σ => σ = Function.update σ0 r 0) (SHT.asgV (by simp [Ex.depth]) ?_)
    ((SHT.forL cx.I.n Inv (Tb := 35) (by norm_num) (by simp [Ex.depth]) (by omega) ?_ ?_ ?_ ?_).mono
      (fun σ h => h) ?_ le_rfl)
  · rintro σ rfl; exact ⟨by omega, 0, EV.c0, rfl⟩
  · rintro σ rfl
    refine ⟨(Fr.rfl'.upd (Or.inl rfl) _).upd (Or.inr (Or.inl rfl)) _, fun i hi => ?_, ?_⟩
    · exact absurd hi (by simp [posIn])
    · rw [upd_ne hr35, Function.update_self]; simp [posIn]
  · rintro k σ _ ⟨hF, _⟩
    exact ⟨by norm_num [Ex.ok], by simp [Ex.eval, (hF.base hB0 hSw).h21]⟩
  · rintro k σ z ⟨hF, hA, hr'⟩
    exact ⟨hF.upd (Or.inr (Or.inl rfl)) _, hA.upd (fun i hi => by unfold Cx.ar; omega) _,
      by rw [upd_ne hr35]; exact hr'⟩
  · intro v hv
    apply SHT.pin
    rintro σ ⟨⟨hF, hA, hr'⟩, h35⟩
    have hB := hF.base hB0 hSw
    have ea : EV cx.W σ (RA 5 35) (clsf cx Δ' d v) :=
      EV_RA hB (by norm_num) h35 (by unfold Cx.ar; omega)
        ((hF _ (by
          unfold SLst Sl Cx.ar; rintro (h | h | ⟨h1, h2⟩)
          · omega
          · omega
          · rcases Nat.lt_or_gt_of_ne hj5 with h' | h'
            · have : (j + 1) * cx.L ≤ 5 * cx.L := Nat.mul_le_mul_right _ h'
              nlinarith
            · have : 6 * cx.L ≤ j * cx.L := Nat.mul_le_mul_right _ h'
              nlinarith)).trans (hcls v hv))
    have eb : EV cx.W σ (.c c) c := EV.c (by omega)
    refine (SHT.ifEq (T1 := 13) (T2 := 0) (by simp [RA_depth]) (by simp [Ex.depth])
      (by rintro σ' rfl; exact ⟨ea.1, eb.1⟩) ?_ ?_).cost_le (by simp [RA, AR, Ex.size])
    · apply SHT.pin; rintro σ' ⟨rfl, heq⟩
      rw [ea.2, eb.2] at heq
      have hvS : v ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 hv, heq⟩
      have hps : posIn S (v + 1) = posIn S v + 1 := by rw [posIn_succ, if_pos hvS]
      have hpv := hpos v
      refine (SHT.seq (R := fun τ => τ = Function.update σ' (cx.ar j (posIn S v)) v)
        (SHT.waV (cx := cx) (j := j) (r := r) (v := .v 35) (by simp [Ex.depth]) ?_)
        (SHT.asgV (i := r) (e := .add (.v r) (.c 1)) (by simp [Ex.depth]) ?_)).cost_le
        (by simp [AR, Ex.size])
      · intro τ hτ; subst hτ
        exact ⟨hB, by omega, posIn S v, v, hr', by unfold Cx.ar; omega, EV.v (by norm_num) h35, rfl⟩
      · rintro τ rfl
        have hrr : Function.update σ' (cx.ar j (posIn S v)) (v : ℤ) r = posIn S v := by
          rw [upd_ne (by unfold Cx.ar; omega)]; exact hr'
        refine ⟨by omega, _, EV.addN (EV.v (by omega) hrr) (EV.one (by omega)) (by omega), ?_, ?_⟩
        · refine ⟨((hF.upd (Or.inr (Or.inr (Sl_ar cx (by omega)))) _).upd (Or.inl rfl) _), ?_, ?_⟩
          · rw [hps]
            refine (hA.snoc (z := (v : ℤ)) ?_).upd (fun i hi => by unfold Cx.ar; omega) _
            show (v : ℤ) = (atIn S (posIn S v) : ℤ); rw [atIn_posIn hvS]
          · rw [Function.update_self, hps]
        · rw [upd_ne hr35.symm, upd_ne (by unfold Cx.ar; omega)]; exact h35
    · apply (SHT.skip _).mono _ (fun _ h => h) le_rfl
      rintro σ' ⟨rfl, hne⟩
      rw [ea.2, eb.2] at hne
      have hvS : v ∉ S := fun h => hne (Finset.mem_filter.1 h).2
      have hps : posIn S (v + 1) = posIn S v := by rw [posIn_succ, if_neg hvS]; rfl
      exact ⟨⟨hF, by rw [hps]; exact hA, by rw [hps]; exact hr'⟩, h35⟩
  · rintro σ ⟨⟨hF, hA, hr'⟩, _⟩
    have : posIn S cx.I.n = S.card := posIn_of_subset (CS_sub cx Δ' d c)
    rw [this] at hA hr'
    exact ⟨hF, hA, hr'⟩

theorem Room.pw {cx : Cx} {C D : ℕ} (h : Room cx C D) {e : ℕ} (he : e ≤ 4 * cx.L ^ 2 + 64 * cx.L + 64) :
    2 ^ e < 2 ^ cx.W :=
  lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) he) h.big

def SPow (cx : Cx) (a : ℕ) : Prop := a = 35 ∨ Sl cx 18 a

theorem pow_ht (cx : Cx) {C D : ℕ} (hRm : Room cx C D) (σ0 : ℕ → ℤ) (hB0 : Base cx σ0) :
    SHT cx.W POW (· = σ0)
      (fun σ => Fr σ0 (SPow cx) σ ∧ Arr cx 18 (cx.I.n + 1) (fun i => (2 : ℤ) ^ i) σ)
      (9 + forCost cx.I.n 1 20) := by
  have hZ := cx.Z_eq; have hnL := cx.n_le_L
  have hR := hRm.roomA; unfold RoomA at hR
  have hSw : ∀ a, SPow cx a → Wr cx a := fun a ha => by
    rcases ha with h | h
    · unfold Wr; omega
    · exact Sl_wr cx h
  have hLg := cx.L_ge
  have hn1 : cx.I.n + 1 ≤ cx.L := by nlinarith
  have hpw : ∀ i ≤ cx.I.n + 1, 2 ^ i < 2 ^ cx.W := fun i hi => hRm.pw (by nlinarith)
  let Inv : ℕ → (ℕ → ℤ) → Prop := fun v σ => Fr σ0 (SPow cx) σ ∧ Arr cx 18 (v + 1) (fun i => (2 : ℤ) ^ i) σ
  refine SHT.seq (R := fun σ => Fr σ0 (SPow cx) σ ∧ Arr cx 18 1 (fun i => (2 : ℤ) ^ i) σ)
    (SHT.wrV (by simp [AR, Ex.depth]) (by simp [Ex.depth]) ?_)
    ((SHT.forL cx.I.n Inv (Tb := 20) (by norm_num) (by simp [Ex.depth]) (by omega) ?_ ?_ ?_ ?_).mono
      (fun σ h => h) (fun σ h => h.1) le_rfl)
  · rintro σ rfl
    refine ⟨cx.ar 18 0, 1, EV_AR hB0 (EV.eq EV.c0 (by simp)) (by unfold Cx.ar; omega),
      EV.c1 (by omega), by unfold Cx.ar; omega, Fr.rfl'.upd (Or.inr (Sl_ar cx (by omega))) _, ?_⟩
    have := Arr.snoc (cx := cx) (j := 18) (N := 0) (f := fun i => (2 : ℤ) ^ i) (σ := σ)
      (fun i hi => absurd hi (Nat.not_lt_zero i)) (z := 1) (by simp)
    simpa using this
  · rintro σ ⟨hF, hA⟩
    exact ⟨hF.upd (Or.inl rfl) _, hA.upd (fun i hi => by unfold Cx.ar; omega) _⟩
  · rintro k σ _ ⟨hF, _⟩
    exact ⟨by norm_num [Ex.ok], by simp [Ex.eval, (hF.base hB0 hSw).h21]⟩
  · rintro k σ z ⟨hF, hA⟩
    exact ⟨hF.upd (Or.inl rfl) _, hA.upd (fun i hi => by unfold Cx.ar; omega) _⟩
  · intro v hv
    apply SHT.wrV (by simp [AR, Ex.depth]) (by simp [P2, RA, AR, Ex.depth])
    rintro σ ⟨⟨hF, hA⟩, h35⟩
    have hB := hF.base hB0 hSw
    have e1 : EV cx.W σ (P2 35) ((2 : ℤ) ^ v) :=
      EV_RA hB (by norm_num) h35 (by unfold Cx.ar; omega) (hA v (by omega))
    have hv2 := hpw (v + 1) (by omega)
    refine ⟨cx.ar 18 (v + 1), 2 * 2 ^ v,
      EV_AR hB (EV.addN (EV.v (by norm_num) h35) (EV.one (by omega)) (by omega)) (by unfold Cx.ar; omega),
      EV.mul (EV.c (by rw [show (2:ℤ).natAbs = 2 from rfl]; omega)) e1 (by
        rw [show (2 : ℤ) * 2 ^ v = ((2 ^ (v + 1) : ℕ) : ℤ) by push_cast; ring, Int.natAbs_natCast]; exact hv2),
      by unfold Cx.ar; omega, ⟨hF.upd (Or.inr (Sl_ar cx (by omega))) _, hA.snoc (by ring)⟩,
      by rw [upd_ne (by unfold Cx.ar; omega)]; exact h35⟩

noncomputable def prodf (cx : Cx) (Δ' d j : ℕ) : ℤ :=
  ∏ i ∈ Finset.range j, (szN cx.I (atIn (CS cx Δ' d 2) i) : ℤ)

theorem szN_le (cx : Cx) {v : ℕ} (hv : v < cx.I.n) : szN cx.I v ≤ cx.L := by
  have := cx.offN_lt v hv; omega

theorem prodf_bnd (cx : Cx) (Δ' d j : ℕ) (hj : j ≤ (CS cx Δ' d 2).card) :
    0 ≤ prodf cx Δ' d j ∧ prodf cx Δ' d j ≤ ((cx.L ^ cx.L : ℕ) : ℤ) := by
  have hc := CS_card_le cx Δ' d 2
  have hnL := cx.n_le_L
  have hL1 : 1 ≤ cx.L := by have := cx.L_ge; omega
  unfold prodf
  refine ⟨Finset.prod_nonneg fun i _ => by positivity, ?_⟩
  have : ∏ i ∈ Finset.range j, szN cx.I (atIn (CS cx Δ' d 2) i) ≤ cx.L ^ cx.L := by
    calc _ ≤ cx.L ^ (Finset.range j).card := Finset.prod_le_pow_card _ _ _ (fun i hi =>
            szN_le cx (atIn_lt cx Δ' d 2 (by simp at hi; omega)))
      _ ≤ cx.L ^ cx.L := Nat.pow_le_pow_right hL1 (by simp; omega)
  exact_mod_cast this

theorem LpowL_lt (cx : Cx) : cx.L ^ cx.L < 2 ^ (4 * cx.L ^ 2 + 64 * cx.L + 64) := by
  calc cx.L ^ cx.L < (2 ^ cx.L) ^ cx.L := Nat.pow_lt_pow_left Nat.lt_two_pow_self (by
          have := cx.L_ge; omega)
    _ = 2 ^ (cx.L * cx.L) := by rw [← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

theorem prods_ht (cx : Cx) (Δ' d : ℕ) {C D : ℕ} (hRm : Room cx C D) (σ0 : ℕ → ℤ) (hB0 : Base cx σ0)
    (hl2 : Arr cx 21 (CS cx Δ' d 2).card (fun i => (atIn (CS cx Δ' d 2) i : ℤ)) σ0)
    (h29 : σ0 29 = (CS cx Δ' d 2).card) (hsz : ∀ u < cx.I.n, σ0 (cx.ar 1 u) = szN cx.I u) :
    SHT cx.W PRODS (· = σ0)
      (fun σ => Fr σ0 (fun a => a = 30 ∨ a = 35) σ ∧ σ 30 = prodf cx Δ' d (CS cx Δ' d 2).card)
      (2 + forCost (CS cx Δ' d 2).card 1 18) := by
  have hZ := cx.Z_eq; have hnL := cx.n_le_L
  have hR := hRm.roomA; unfold RoomA at hR
  have hbig := lt_trans (LpowL_lt cx) hRm.big
  have hc := CS_card_le cx Δ' d 2
  let P : (ℕ → ℤ) → Prop := fun σ => Fr σ0 (fun a => a = 30 ∨ a = 35) σ
  have hfr : ∀ σ, P σ → ∀ a, a ≠ 30 → a ≠ 35 → σ a = σ0 a := fun σ h a h1 h2 => h a (by omega)
  have hBP : ∀ σ, P σ → Base cx σ := fun σ h => h.base hB0 (fun a ha => by unfold Wr; omega)
  refine SHT.seq (R := fun σ => P σ ∧ σ 30 = prodf cx Δ' d 0) (SHT.asgV (by simp [Ex.depth]) ?_) ?_
  · rintro σ rfl
    exact ⟨by norm_num, 1, EV.c1 (by omega), Fr.rfl'.upd (Or.inl rfl) _, by simp [prodf]⟩
  have := fold_ht (W := cx.W) (i := 35) (r := 30) (hi := .v 29) (E := .mul (.v 30) (.rd (AR 1 (RA 21 35))))
    (CS cx Δ' d 2).card P (prodf cx Δ' d) (by norm_num) (by norm_num) (by norm_num) (by simp [Ex.depth])
    (by simp [RA, AR, Ex.depth]) (by omega) (fun σ z h => h.upd (Or.inr rfl) z)
    (fun σ z h => h.upd (Or.inl rfl) z)
    (fun σ h => ⟨by norm_num [Ex.ok], by simp [Ex.eval, hfr σ h 29 (by omega) (by omega), h29]⟩)
    (by
      intro j hj σ hP h35 h30
      have hB := hBP σ hP
      have hu := atIn_lt cx Δ' d 2 hj
      have e1 : EV cx.W σ (RA 21 35) ((atIn (CS cx Δ' d 2) j : ℕ) : ℤ) :=
        EV_RA hB (by norm_num) h35 (by unfold Cx.ar; omega)
          ((hfr σ hP _ (by unfold Cx.ar; omega) (by unfold Cx.ar; omega)).trans (hl2 j hj))
      have e2 : EV cx.W σ (.rd (AR 1 (RA 21 35))) (szN cx.I (atIn (CS cx Δ' d 2) j) : ℤ) :=
        EV.rd (EV_AR hB e1 (by unfold Cx.ar; omega)) (by unfold Cx.ar; omega)
          ((hfr σ hP _ (by unfold Cx.ar; omega) (by unfold Cx.ar; omega)).trans (hsz _ hu))
      have hb := prodf_bnd cx Δ' d (j + 1) (by omega)
      refine (EV.mul (EV.v (by norm_num) h30) e2 ?_).eq ?_
      · have e : prodf cx Δ' d j * (szN cx.I (atIn (CS cx Δ' d 2) j) : ℤ) = prodf cx Δ' d (j + 1) := by
          unfold prodf; rw [Finset.prod_range_succ]
        rw [e]; exact nabN hb.1 hb.2 hbig
      · unfold prodf; rw [Finset.prod_range_succ])
  exact (this.mono (fun σ h => h) (fun σ h => h.1) le_rfl).cost_le (by simp [RA, AR, Ex.size])

theorem card01 (cx : Cx) (Δ' d : ℕ) : (CS cx Δ' d 0).card + (CS cx Δ' d 1).card ≤ cx.I.n := by
  rw [← Finset.card_union_of_disjoint]
  · have := Finset.card_le_card (Finset.union_subset (CS_sub cx Δ' d 0) (CS_sub cx Δ' d 1)); simpa using this
  · rw [Finset.disjoint_left]; intro v h0 h1
    have := (Finset.mem_filter.1 h0).2; have := (Finset.mem_filter.1 h1).2; omega

theorem Arr.frL {cx : Cx} {j j' N r : ℕ} {f : ℕ → ℤ} {σ1 σ : ℕ → ℤ} (h : Arr cx j N f σ1)
    (hF : Fr σ1 (SLst cx j' r) σ) (hjj : j ≠ j') (hN : N ≤ cx.L) (hr : r < 64) : Arr cx j N f σ :=
  h.fr hF (fun i hi => by
    have hZ := cx.Z_eq
    rintro (h' | h' | h')
    · unfold Cx.ar at h'; omega
    · unfold Cx.ar at h'; omega
    · exact not_Sl_ar cx (by omega) hjj h')

structure SU (cx : Cx) (Δ' d : ℕ) (σ : ℕ → ℤ) : Prop where
  l0 : Arr cx 14 (CS cx Δ' d 0).card (fun i => (atIn (CS cx Δ' d 0) i : ℤ)) σ
  r27 : σ 27 = (CS cx Δ' d 0).card
  l1 : Arr cx 16 (CS cx Δ' d 1).card (fun i => (atIn (CS cx Δ' d 1) i : ℤ)) σ
  r28 : σ 28 = (CS cx Δ' d 1).card
  l2 : Arr cx 21 (CS cx Δ' d 2).card (fun i => (atIn (CS cx Δ' d 2) i : ℤ)) σ
  r29 : σ 29 = (CS cx Δ' d 2).card
  pw : Arr cx 18 (cx.I.n + 1) (fun i => (2 : ℤ) ^ i) σ
  r32 : σ 32 = 2 ^ (CS cx Δ' d 0).card
  r34 : σ 34 = 2 ^ ((CS cx Δ' d 1).card + (CS cx Δ' d 0).card)
  r30 : σ 30 = prodf cx Δ' d (CS cx Δ' d 2).card
  r33 : σ 33 = cx.Z + 64 * cx.L
  r31 : σ 31 = 0

def SSet (cx : Cx) (a : ℕ) : Prop :=
  (27 ≤ a ∧ a ≤ 36) ∨ Sl cx 14 a ∨ Sl cx 16 a ∨ Sl cx 21 a ∨ Sl cx 18 a

theorem SSet_wr (cx : Cx) (a : ℕ) (h : SSet cx a) : Wr cx a := by
  rcases h with h | h | h | h | h
  · unfold Wr; omega
  all_goals exact Sl_wr cx h

noncomputable def SETUPc (cx : Cx) (Δ' d : ℕ) : ℕ :=
  3 * (2 + forCost cx.I.n 1 35) + (9 + forCost cx.I.n 1 20) + 9 + 4 + 9 +
    (2 + forCost (CS cx Δ' d 2).card 1 18) + 6 + 2

theorem setup_ht (cx : Cx) (Δ' d : ℕ) {C D : ℕ} (hRm : Room cx C D) (σ0 : ℕ → ℤ) (hB0 : Base cx σ0)
    (hcls : Arr cx 5 cx.I.n (clsf cx Δ' d) σ0) (hsz : ∀ u < cx.I.n, σ0 (cx.ar 1 u) = szN cx.I u) :
    SHT cx.W SETUP (· = σ0) (fun σ => Fr σ0 (SSet cx) σ ∧ SU cx Δ' d σ) (SETUPc cx Δ' d) := by
  have hZ := cx.Z_eq; have hnL := cx.n_le_L
  have hRA := hRm.roomA; have hR := hRA; unfold RoomA at hR
  have hlin := hRm.lin
  have hc01 := card01 cx Δ' d
  have hc2 := CS_card_le cx Δ' d 2
  set m := (CS cx Δ' d 0).card with hm
  set q := (CS cx Δ' d 1).card with hq
  set nv := (CS cx Δ' d 2).card with hnv
  let F : (ℕ → ℤ) → Prop := fun σ => Fr σ0 (SSet cx) σ
  have hFB : ∀ σ, F σ → Base cx σ := fun σ h => h.base hB0 (SSet_wr cx)
  have hF5 : ∀ σ, F σ → Arr cx 5 cx.I.n (clsf cx Δ' d) σ := fun σ h => hcls.fr h (fun i hi => by
    rintro (h' | h' | h' | h' | h')
    · unfold Cx.ar at h'; omega
    all_goals exact not_Sl_ar cx (by omega) (by norm_num) h')
  have hF1 : ∀ σ, F σ → ∀ u < cx.I.n, σ (cx.ar 1 u) = szN cx.I u := fun σ h u hu =>
    (h _ (by
      rintro (h' | h' | h' | h' | h')
      · unfold Cx.ar at h'; omega
      all_goals exact not_Sl_ar cx (by omega) (by norm_num) h')).trans (hsz u hu)
  have hFL : ∀ σ1 σ j r, F σ1 → Fr σ1 (SLst cx j r) σ → (j = 14 ∨ j = 16 ∨ j = 21) → 27 ≤ r → r ≤ 29 →
      F σ := fun σ1 σ j r h1 h hj hr1 hr2 => h1.trans (h.mono (fun a ha => by
        rcases ha with h' | h' | h'
        · exact Or.inl (by omega)
        · exact Or.inl (by omega)
        · rcases hj with rfl | rfl | rfl
          · exact Or.inr (Or.inl h')
          · exact Or.inr (Or.inr (Or.inl h'))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h')))))
  let A1 : (ℕ → ℤ) → Prop := fun σ => Arr cx 14 m (fun i => (atIn (CS cx Δ' d 0) i : ℤ)) σ ∧ σ 27 = m
  let A2 : (ℕ → ℤ) → Prop := fun σ => Arr cx 16 q (fun i => (atIn (CS cx Δ' d 1) i : ℤ)) σ ∧ σ 28 = q
  let A3 : (ℕ → ℤ) → Prop := fun σ => Arr cx 21 nv (fun i => (atIn (CS cx Δ' d 2) i : ℤ)) σ ∧ σ 29 = nv
  let A4 : (ℕ → ℤ) → Prop := fun σ => Arr cx 18 (cx.I.n + 1) (fun i => (2 : ℤ) ^ i) σ
  let K : (ℕ → ℤ) → Prop := fun σ => F σ ∧ A1 σ ∧ A2 σ ∧ A3 σ ∧ A4 σ
  have hn1 : cx.I.n + 1 ≤ cx.L := by nlinarith [cx.L_ge]
  have hK : ∀ σ1 σ, K σ1 → F σ → (∀ a, (a < 30 ∨ cx.Z ≤ a) → σ a = σ1 a) → K σ := by
    rintro σ1 σ ⟨_, ⟨a1, r1⟩, ⟨a2, r2⟩, ⟨a3, r3⟩, a4⟩ hF h
    refine ⟨hF, ⟨fun i hi => (h _ (by unfold Cx.ar; omega)).trans (a1 i hi), (h 27 (by omega)).trans r1⟩,
      ⟨fun i hi => (h _ (by unfold Cx.ar; omega)).trans (a2 i hi), (h 28 (by omega)).trans r2⟩,
      ⟨fun i hi => (h _ (by unfold Cx.ar; omega)).trans (a3 i hi), (h 29 (by omega)).trans r3⟩,
      fun i hi => (h _ (by unfold Cx.ar; omega)).trans (a4 i hi)⟩
  have hKu : ∀ σ a (z : ℤ), K σ → 30 ≤ a → a ≤ 36 → K (Function.update σ a z) := fun σ a z hk h1 h2 =>
    hK σ _ hk (hk.1.upd (Or.inl ⟨by omega, h2⟩) z) (fun b hb => upd_ne (by omega))

  have s1 : SHT cx.W (LIST 0 14 27) (· = σ0) (fun σ => F σ ∧ A1 σ) (2 + forCost cx.I.n 1 35) :=
    (list_ht cx Δ' d 0 14 27 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hRA σ0 hB0
      hcls).mono (fun σ h => h) (fun σ ⟨hF, hA, hr⟩ => ⟨hFL σ0 σ 14 27 Fr.rfl' hF (Or.inl rfl) le_rfl
        (by norm_num), hA, hr⟩) le_rfl
  have s2 : SHT cx.W (LIST 1 16 28) (fun σ => F σ ∧ A1 σ) (fun σ => F σ ∧ A1 σ ∧ A2 σ)
      (2 + forCost cx.I.n 1 35) := by
    apply SHT.pin; rintro σ1 ⟨hF, hA, hr⟩
    refine (list_ht cx Δ' d 1 16 28 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hRA σ1
      (hFB σ1 hF) (hF5 σ1 hF)).mono (fun σ h => h) ?_ le_rfl
    rintro σ ⟨hF', hA', hr'⟩
    exact ⟨hFL σ1 σ 16 28 hF hF' (Or.inr (Or.inl rfl)) (by norm_num) (by norm_num),
      ⟨hA.frL hF' (by norm_num) (by omega) (by norm_num), by rw [hF' 27 (by unfold SLst Sl Cx.ar; omega)]; exact hr⟩,
      hA', hr'⟩
  have s3 : SHT cx.W (LIST 2 21 29) (fun σ => F σ ∧ A1 σ ∧ A2 σ) (fun σ => F σ ∧ A1 σ ∧ A2 σ ∧ A3 σ)
      (2 + forCost cx.I.n 1 35) := by
    apply SHT.pin; rintro σ1 ⟨hF, ⟨hA, hr⟩, ⟨hA2, hr2⟩⟩
    refine (list_ht cx Δ' d 2 21 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hRA σ1
      (hFB σ1 hF) (hF5 σ1 hF)).mono (fun σ h => h) ?_ le_rfl
    rintro σ ⟨hF', hA', hr'⟩
    exact ⟨hFL σ1 σ 21 29 hF hF' (Or.inr (Or.inr rfl)) (by norm_num) (by norm_num),
      ⟨hA.frL hF' (by norm_num) (by omega) (by norm_num), by rw [hF' 27 (by unfold SLst Sl Cx.ar; omega)]; exact hr⟩,
      ⟨hA2.frL hF' (by norm_num) (by omega) (by norm_num), by rw [hF' 28 (by unfold SLst Sl Cx.ar; omega)]; exact hr2⟩,
      hA', hr'⟩
  have s4 : SHT cx.W POW (fun σ => F σ ∧ A1 σ ∧ A2 σ ∧ A3 σ) K (9 + forCost cx.I.n 1 20) := by
    apply SHT.pin; rintro σ1 ⟨hF, ⟨hA, hr⟩, ⟨hA2, hr2⟩, ⟨hA3, hr3⟩⟩
    refine (pow_ht cx hRm σ1 (hFB σ1 hF)).mono (fun σ h => h) ?_ le_rfl
    rintro σ ⟨hF', hA'⟩
    have hns : ∀ a, (a < 30 ∨ cx.Z ≤ a) → ¬ SPow cx a → σ a = σ1 a := fun a _ h => hF' a h
    have hF2 : F σ := hF.trans (hF'.mono (fun a ha => by
      rcases ha with h' | h'
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inr (Or.inr (Or.inr h')))))
    have nS : ∀ j N, j ≠ 18 → N ≤ cx.L → ∀ i < N, ¬ SPow cx (cx.ar j i) := fun j N hj hN i hi h' => by
      rcases h' with h' | h'
      · unfold Cx.ar at h'; omega
      · exact not_Sl_ar cx (by omega) hj h'
    exact ⟨hF2, ⟨hA.fr hF' (nS 14 m (by norm_num) (by omega)), by rw [hF' 27 (by unfold SPow Sl Cx.ar; omega)]; exact hr⟩,
      ⟨hA2.fr hF' (nS 16 q (by norm_num) (by omega)), by rw [hF' 28 (by unfold SPow Sl Cx.ar; omega)]; exact hr2⟩,
      ⟨hA3.fr hF' (nS 21 nv (by norm_num) (by omega)), by rw [hF' 29 (by unfold SPow Sl Cx.ar; omega)]; exact hr3⟩, hA'⟩

  have hpw : ∀ e ≤ cx.I.n, 2 ^ e < 2 ^ cx.W := fun e he => hRm.pw (by nlinarith)
  have s5 : SHT cx.W (.asg 32 (P2 27)) K (fun σ => K σ ∧ σ 32 = 2 ^ m) 9 := by
    apply SHT.asgV (by simp [P2, RA, AR, Ex.depth])
    intro σ hk
    refine ⟨by norm_num, _, EV_RA (hFB σ hk.1) (by norm_num) hk.2.1.2 (by unfold Cx.ar; omega)
      (hk.2.2.2.2 m (by omega)), hKu σ _ _ hk (by norm_num) (by norm_num), Function.update_self _ _ _⟩
  have s6 : SHT cx.W (.asg 36 (.add (.v 28) (.v 27))) (fun σ => K σ ∧ σ 32 = 2 ^ m)
      (fun σ => (K σ ∧ σ 32 = 2 ^ m) ∧ σ 36 = (q + m : ℕ)) 4 := by
    apply SHT.asgV (by simp [Ex.depth])
    rintro σ ⟨hk, h32⟩
    exact ⟨by norm_num, _, EV.addN (EV.v (by norm_num) hk.2.2.1.2) (EV.v (by norm_num) hk.2.1.2) (by omega),
      ⟨hKu σ _ _ hk (by norm_num) (by norm_num), by rw [upd_ne (by norm_num)]; exact h32⟩, Function.update_self _ _ _⟩
  have s7 : SHT cx.W (.asg 34 (P2 36)) (fun σ => (K σ ∧ σ 32 = 2 ^ m) ∧ σ 36 = (q + m : ℕ))
      (fun σ => K σ ∧ σ 32 = 2 ^ m ∧ σ 34 = 2 ^ (q + m)) 9 := by
    apply SHT.asgV (by simp [P2, RA, AR, Ex.depth])
    rintro σ ⟨⟨hk, h32⟩, h36⟩
    exact ⟨by norm_num, _, EV_RA (hFB σ hk.1) (by norm_num) h36 (by unfold Cx.ar; omega)
      (hk.2.2.2.2 (q + m) (by omega)), hKu σ _ _ hk (by norm_num) (by norm_num),
      by rw [upd_ne (by norm_num)]; exact h32, Function.update_self _ _ _⟩
  have s8 : SHT cx.W PRODS (fun σ => K σ ∧ σ 32 = 2 ^ m ∧ σ 34 = 2 ^ (q + m))
      (fun σ => (K σ ∧ σ 32 = 2 ^ m ∧ σ 34 = 2 ^ (q + m)) ∧ σ 30 = prodf cx Δ' d nv)
      (2 + forCost nv 1 18) := by
    apply SHT.pin; rintro σ1 ⟨hk, h32, h34⟩
    refine (prods_ht cx Δ' d hRm σ1 (hFB σ1 hk.1) hk.2.2.2.1.1 hk.2.2.2.1.2 (hF1 σ1 hk.1)).mono
      (fun σ h => h) ?_ le_rfl
    rintro σ ⟨hF', h30⟩
    have hF2 : F σ := hk.1.trans (hF'.mono (fun a ha => Or.inl (by omega)))
    exact ⟨⟨hK σ1 σ hk hF2 (fun a ha => hF' a (by omega)), by rw [hF' 32 (by omega)]; exact h32,
      by rw [hF' 34 (by omega)]; exact h34⟩, h30⟩
  have s9 : SHT cx.W (.asg 33 (.add (.v 22) (.mul (.c 64) (.v 16))))
      (fun σ => (K σ ∧ σ 32 = 2 ^ m ∧ σ 34 = 2 ^ (q + m)) ∧ σ 30 = prodf cx Δ' d nv)
      (fun σ => ((K σ ∧ σ 32 = 2 ^ m ∧ σ 34 = 2 ^ (q + m)) ∧ σ 30 = prodf cx Δ' d nv) ∧
        σ 33 = (cx.Z + 64 * cx.L : ℕ)) 6 := by
    apply SHT.asgV (by simp [Ex.depth])
    rintro σ ⟨⟨hk, h32, h34⟩, h30⟩
    have hB := hFB σ hk.1
    exact ⟨by norm_num, _, EV.addN (EV.v (by norm_num) hB.h22)
      (EV.mulN (EV.cN (z := 64) (by omega)) (EV.v (by norm_num) hB.h16) (by omega)) (by omega),
      ⟨⟨hKu σ _ _ hk (by norm_num) (by norm_num), by rw [upd_ne (by norm_num)]; exact h32,
        by rw [upd_ne (by norm_num)]; exact h34⟩, by rw [upd_ne (by norm_num)]; exact h30⟩,
      Function.update_self _ _ _⟩
  have s10 : SHT cx.W (.asg 31 (.c 0))
      (fun σ => ((K σ ∧ σ 32 = 2 ^ m ∧ σ 34 = 2 ^ (q + m)) ∧ σ 30 = prodf cx Δ' d nv) ∧
        σ 33 = (cx.Z + 64 * cx.L : ℕ))
      (fun σ => Fr σ0 (SSet cx) σ ∧ SU cx Δ' d σ) 2 := by
    apply SHT.asgV (by simp [Ex.depth])
    rintro σ ⟨⟨⟨hk, h32, h34⟩, h30⟩, h33⟩
    have hk' := hKu σ 31 0 hk (by norm_num) (by norm_num)
    obtain ⟨hF, ⟨a1, r1⟩, ⟨a2, r2⟩, ⟨a3, r3⟩, a4⟩ := hk'
    refine ⟨by norm_num, 0, EV.c0, hF, ⟨a1, r1, a2, r2, a3, r3, a4, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [upd_ne (by norm_num)]; exact_mod_cast h32
    · rw [upd_ne (by norm_num)]; exact_mod_cast h34
    · rw [upd_ne (by norm_num)]; exact h30
    · rw [upd_ne (by norm_num)]; exact_mod_cast h33
    · exact Function.update_self _ _ _
  simp only [SETUP, St.seqs]
  refine (SHT.seq s1 (SHT.seq s2 (SHT.seq s3 (SHT.seq s4 (SHT.seq s5 (SHT.seq s6 (SHT.seq s7
    (SHT.seq s8 (SHT.seq s9 s10))))))))).cost_le ?_
  unfold SETUPc; rw [← hnv]; omega

end KColoringFaster.ZB
end

section
open Classical

namespace KColoringFaster.ZB
open KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc KColoringFaster.RAM KColoringFaster.TB

variable (cx : Cx) (Δ' d : ℕ)

noncomputable def v0L (i : ℕ) : ℕ := atIn (CS cx Δ' d 2) i

noncomputable def rdx (i : ℕ) : ℕ := szN cx.I (v0L cx Δ' d i)

noncomputable def pre (i : ℕ) : ℕ := ∏ i' ∈ Finset.range i, rdx cx Δ' d i'

noncomputable def dig (t i : ℕ) : ℕ := t / pre cx Δ' d i % rdx cx Δ' d i

noncomputable def czf (t i : ℕ) : ℕ := colN cx.I (v0L cx Δ' d i) (dig cx Δ' d t i)

theorem prodf_eq (j : ℕ) : prodf cx Δ' d j = (pre cx Δ' d j : ℤ) := by
  unfold prodf pre rdx v0L; push_cast; rfl

theorem pre_succ (i : ℕ) : pre cx Δ' d (i + 1) = pre cx Δ' d i * rdx cx Δ' d i := by
  unfold pre; rw [Finset.prod_range_succ]

theorem rdx_pos {t i : ℕ} (ht : t < pre cx Δ' d (CS cx Δ' d 2).card) (hi : i < (CS cx Δ' d 2).card) :
    0 < rdx cx Δ' d i := by
  rcases Nat.eq_zero_or_pos (rdx cx Δ' d i) with h | h
  · exfalso
    have : pre cx Δ' d (CS cx Δ' d 2).card = 0 :=
      Finset.prod_eq_zero (Finset.mem_range.2 hi) h
    omega
  · exact h

theorem pre_le (j : ℕ) (hj : j ≤ (CS cx Δ' d 2).card) : pre cx Δ' d j ≤ cx.L ^ cx.L := by
  have := (prodf_bnd cx Δ' d j hj).2; rw [prodf_eq] at this; exact_mod_cast this

def SDec (a : ℕ) : Prop := (35 ≤ a ∧ a ≤ 38) ∨ a = 54 ∨ Sl cx 22 a

theorem SDec_wr (a : ℕ) (h : SDec cx a) : Wr cx a := by
  rcases h with h | h | h
  · unfold Wr; omega
  · unfold Wr; omega
  · exact Sl_wr cx h

theorem dec_ht {C D : ℕ} (hRm : Room cx C D) (σ0 : ℕ → ℤ) (hB0 : Base cx σ0) (t : ℕ)
    (ht : t < pre cx Δ' d (CS cx Δ' d 2).card) (h53 : σ0 53 = t)
    (h29 : σ0 29 = (CS cx Δ' d 2).card)
    (hl2 : Arr cx 21 (CS cx Δ' d 2).card (fun i => (atIn (CS cx Δ' d 2) i : ℤ)) σ0)
    (hoff : ∀ u < cx.I.n, σ0 (cx.ar 0 u) = cx.iB + offN cx.I u)
    (hsz : ∀ u < cx.I.n, σ0 (cx.ar 1 u) = szN cx.I u) :
    SHT cx.W DEC (· = σ0)
      (fun σ => Fr σ0 (SDec cx) σ ∧ Arr cx 22 (CS cx Δ' d 2).card (fun i => (czf cx Δ' d t i : ℤ)) σ)
      (2 + forCost (CS cx Δ' d 2).card 1 55) := by
  have hZ := cx.Z_eq; have hnL := cx.n_le_L; have hiB := cx.iB_eq
  have hR := hRm.roomA; unfold RoomA at hR
  have hbig := lt_trans (LpowL_lt cx) hRm.big
  have hc := CS_card_le cx Δ' d 2
  have hn1 : cx.I.n + 1 ≤ cx.L := by nlinarith [cx.L_ge]
  set nv := (CS cx Δ' d 2).card with hnv
  have hpt : t < cx.L ^ cx.L := lt_of_lt_of_le ht (pre_le cx Δ' d nv le_rfl)
  have hfr : ∀ σ, Fr σ0 (SDec cx) σ → ∀ a, a < 35 ∨ (cx.Z ≤ a ∧ a < cx.ar 22 0) → σ a = σ0 a :=
    fun σ h a ha => h a (by unfold SDec Sl Cx.ar; unfold Cx.ar at ha; omega)
  let Inv : ℕ → (ℕ → ℤ) → Prop := fun i σ => Fr σ0 (SDec cx) σ ∧
    Arr cx 22 i (fun i => (czf cx Δ' d t i : ℤ)) σ ∧ σ 54 = (t / pre cx Δ' d i : ℕ)
  refine SHT.seq (R := fun σ => σ = Function.update σ0 54 t) (SHT.asgV (by simp [Ex.depth]) ?_)
    ((SHT.forL nv Inv (Tb := 55) (by norm_num) (by simp [Ex.depth]) (by omega) ?_ ?_ ?_ ?_).mono
      (fun σ h => h) (fun σ h => ⟨h.1.1, h.1.2.1⟩) le_rfl)
  · rintro σ rfl; exact ⟨by norm_num, _, EV.v (by norm_num) h53, rfl⟩
  · rintro σ rfl
    refine ⟨(Fr.rfl'.upd (Or.inr (Or.inl rfl)) _).upd (Or.inl (by omega)) _,
      fun i hi => absurd hi (Nat.not_lt_zero i), ?_⟩
    rw [upd_ne (by norm_num), Function.update_self]; simp [pre]
  · rintro k σ _ ⟨hF, _⟩
    exact ⟨by norm_num [Ex.ok], by simp [Ex.eval, hfr σ hF 29 (Or.inl (by norm_num)), h29]⟩
  · rintro k σ z ⟨hF, hA, h54⟩
    exact ⟨hF.upd (Or.inl (by omega)) _, hA.upd (fun i hi => by unfold Cx.ar; omega) _,
      by rw [upd_ne (by norm_num)]; exact h54⟩
  · intro i hi
    apply SHT.pin
    rintro σ1 ⟨⟨hF, hA, h54⟩, h35⟩
    have hB := hF.base hB0 (SDec_wr cx)
    have hu := atIn_lt cx Δ' d 2 hi
    have hrp := rdx_pos cx Δ' d ht hi
    set z := v0L cx Δ' d i with hz
    have hzL : z < cx.I.n := hu
    have hsL := szN_le cx hzL
    have hoffL := cx.offN_lt z hzL
    have hpi : t / pre cx Δ' d i ≤ t := Nat.div_le_self _ _
    have hdg : dig cx Δ' d t i < rdx cx Δ' d i := Nat.mod_lt _ hrp

    have e36 : EV cx.W σ1 (RA 21 35) (z : ℤ) :=
      EV_RA hB (by norm_num) h35 (by unfold Cx.ar; omega)
        ((hfr σ1 hF _ (Or.inr ⟨by unfold Cx.ar; omega, by unfold Cx.ar; omega⟩)).trans (hl2 i hi))
    obtain ⟨σ2, hσ2⟩ : ∃ σ2, σ2 = Function.update σ1 36 (z : ℤ) := ⟨_, rfl⟩
    have t1 : SHT cx.W (.asg 36 (RA 21 35)) (· = σ1) (· = σ2) 9 := by
      apply SHT.asgV (by simp [RA_depth]); rintro σ rfl; exact ⟨by norm_num, _, e36, hσ2.symm⟩
    have hF2 : Fr σ0 (SDec cx) σ2 := hσ2 ▸ hF.upd (Or.inl (by omega)) _
    have hB2 := hF2.base hB0 (SDec_wr cx)
    have r36 : σ2 36 = z := by rw [hσ2, Function.update_self]

    have e37 : EV cx.W σ2 (RA 1 36) (rdx cx Δ' d i : ℤ) :=
      EV_RA hB2 (by norm_num) r36 (by unfold Cx.ar; omega)
        ((hfr σ2 hF2 _ (Or.inr ⟨by unfold Cx.ar; omega, by unfold Cx.ar; omega⟩)).trans (hsz z hzL))
    obtain ⟨σ3, hσ3⟩ : ∃ σ3, σ3 = Function.update σ2 37 (rdx cx Δ' d i : ℤ) := ⟨_, rfl⟩
    have t2 : SHT cx.W (.asg 37 (RA 1 36)) (· = σ2) (· = σ3) 9 := by
      apply SHT.asgV (by simp [RA_depth]); rintro σ rfl; exact ⟨by norm_num, _, e37, hσ3.symm⟩
    have hF3 : Fr σ0 (SDec cx) σ3 := hσ3 ▸ hF2.upd (Or.inl (by omega)) _
    have hB3 := hF3.base hB0 (SDec_wr cx)
    have r37 : σ3 37 = rdx cx Δ' d i := by rw [hσ3, Function.update_self]
    have r54 : σ3 54 = (t / pre cx Δ' d i : ℕ) := by
      rw [hσ3, upd_ne (by norm_num), hσ2, upd_ne (by norm_num), h54]

    have e38 : EV cx.W σ3 (.mod (.v 54) (.v 37)) (dig cx Δ' d t i : ℤ) := by
      refine (EV.mod (EV.v (by norm_num) r54) (EV.v (by norm_num) r37) ?_).eq ?_
      · rw [← Int.natCast_mod, Int.natAbs_natCast]; have := Nat.mod_le (t / pre cx Δ' d i) (rdx cx Δ' d i); omega
      · unfold dig; push_cast; rfl
    obtain ⟨σ4, hσ4⟩ : ∃ σ4, σ4 = Function.update σ3 38 (dig cx Δ' d t i : ℤ) := ⟨_, rfl⟩
    have t3 : SHT cx.W (.asg 38 (.mod (.v 54) (.v 37))) (· = σ3) (· = σ4) 4 := by
      apply SHT.asgV (by simp [Ex.depth]); rintro σ rfl; exact ⟨by norm_num, _, e38, hσ4.symm⟩
    have hF4 : Fr σ0 (SDec cx) σ4 := hσ4 ▸ hF3.upd (Or.inl (by omega)) _

    have e54 : EV cx.W σ4 (.div (.v 54) (.v 37)) (t / pre cx Δ' d (i + 1) : ℕ) := by
      have a54 : σ4 54 = (t / pre cx Δ' d i : ℕ) := by rw [hσ4, upd_ne (by norm_num)]; exact r54
      have a37 : σ4 37 = rdx cx Δ' d i := by rw [hσ4, upd_ne (by norm_num)]; exact r37
      have hq : t / pre cx Δ' d (i + 1) = t / pre cx Δ' d i / rdx cx Δ' d i := by
        rw [pre_succ, Nat.div_div_eq_div_mul]
      refine (EV.div (EV.v (by norm_num) a54) (EV.v (by norm_num) a37) ?_).eq ?_
      · rw [← Int.natCast_div, Int.natAbs_natCast]
        have := Nat.div_le_self (t / pre cx Δ' d i) (rdx cx Δ' d i); omega
      · rw [hq]; push_cast; rfl
    obtain ⟨σ5, hσ5⟩ : ∃ σ5, σ5 = Function.update σ4 54 (t / pre cx Δ' d (i + 1) : ℕ) := ⟨_, rfl⟩
    have t4 : SHT cx.W (.asg 54 (.div (.v 54) (.v 37))) (· = σ4) (· = σ5) 4 := by
      apply SHT.asgV (by simp [Ex.depth]); rintro σ rfl; exact ⟨by norm_num, _, e54, hσ5.symm⟩
    have hF5 : Fr σ0 (SDec cx) σ5 := hσ5 ▸ hF4.upd (Or.inr (Or.inl rfl)) _
    have hB5 := hF5.base hB0 (SDec_wr cx)
    have g5 : ∀ a, a ≠ 36 → a ≠ 37 → a ≠ 38 → a ≠ 54 → σ5 a = σ1 a := fun a h1 h2 h3 h4 => by
      rw [hσ5, upd_ne h4, hσ4, upd_ne h3, hσ3, upd_ne h2, hσ2, upd_ne h1]
    have r36' : σ5 36 = z := by
      rw [hσ5, upd_ne (by norm_num), hσ4, upd_ne (by norm_num), hσ3, upd_ne (by norm_num)]; exact r36
    have r38' : σ5 38 = dig cx Δ' d t i := by rw [hσ5, upd_ne (by norm_num), hσ4, Function.update_self]
    have hdz : dig cx Δ' d t i < szN cx.I z := hdg
    have eo : EV cx.W σ5 (RA 0 36) ((cx.iB + offN cx.I z : ℕ) : ℤ) :=
      EV_RA hB5 (by norm_num) r36' (by unfold Cx.ar; omega)
        ((hfr σ5 hF5 _ (Or.inr ⟨by unfold Cx.ar; omega, by unfold Cx.ar; omega⟩)).trans (by
          rw [hoff z hzL]; push_cast; rfl))
    have ead : EV cx.W σ5 (.add (.add (RA 0 36) (.c 1)) (.v 38))
        ((cx.iB + (offN cx.I z + 1 + dig cx Δ' d t i) : ℕ) : ℤ) :=
      (EV.addN (EV.addN eo (EV.one (by omega)) (by omega)) (EV.v (by norm_num) r38') (by omega)).eq
        (by push_cast; ring)
    have erd : EV cx.W σ5 (.rd (.add (.add (RA 0 36) (.c 1)) (.v 38))) (czf cx Δ' d t i : ℤ) :=
      EV.rd ead (by omega) (by
        rw [hB5.hin _ (by omega), encList_col cx.I z _ hzL hdz]; rfl)
    have t5 : SHT cx.W (WA 22 35 (.rd (.add (.add (RA 0 36) (.c 1)) (.v 38)))) (· = σ5)
        (fun σ => Inv (i + 1) σ ∧ σ 35 = i) 21 := by
      refine (SHT.waV (by simp [RA, AR, Ex.depth]) ?_).cost_le (by simp [RA, AR, Ex.size])
      intro σ hσ; rw [hσ]
      have r35 : σ5 35 = i := by
        rw [g5 35 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; exact h35
      refine ⟨hB5, by norm_num, i, _, r35, by unfold Cx.ar; omega, erd, ⟨hF5.upd (Or.inr (Or.inr (Sl_ar cx (by omega)))) _, ?_, ?_⟩, ?_⟩
      · refine Arr.snoc (fun k hk => ?_) rfl
        rw [g5 _ (by unfold Cx.ar; omega) (by unfold Cx.ar; omega) (by unfold Cx.ar; omega)
          (by unfold Cx.ar; omega)]; exact hA k hk
      · rw [upd_ne (by unfold Cx.ar; omega), hσ5, Function.update_self]
      · rw [upd_ne (by unfold Cx.ar; omega)]; exact r35
    simp only [DECB, St.seqs]
    exact (SHT.seq t1 (SHT.seq t2 (SHT.seq t3 (SHT.seq t4 t5)))).cost_le (by norm_num)

end KColoringFaster.ZB
end

section
open Classical

namespace KColoringFaster.ZB
open KColoringFaster.ListBootstrap KColoringFaster.ListBootstrap.Enc KColoringFaster.RAM KColoringFaster.TB

theorem eqt_ht {W t : ℕ} {a b : Ex} {P Q : (ℕ → ℤ) → Prop} {x y : ℤ} (ht : 16 ≤ t) (hda : a.depth ≤ 15)
    (hdb : b.depth ≤ 15) (hW : 1 < 2 ^ W) (ha : ∀ σ, P σ → EV W σ a x) (hb : ∀ σ, P σ → EV W σ b y)
    (hQ : ∀ σ, P σ → Q (Function.update σ t (if x = y then 1 else 0))) :
    SHT W (EQT t a b) P Q (a.size + b.size + (b.size + a.size + 6) + 4) := by
  refine (SHT.ifEq (T1 := 2) (T2 := 2) hda hdb (fun σ h => ⟨(ha σ h).1, (hb σ h).1⟩) ?_ ?_).cost_le
    (by omega)
  · apply SHT.asgV (by simp [Ex.depth]); rintro σ ⟨hP, he⟩
    rw [(ha σ hP).2, (hb σ hP).2] at he
    refine ⟨ht, 1, EV.c1 hW, ?_⟩
    have := hQ σ hP; rwa [if_pos he] at this
  · apply SHT.asgV (by simp [Ex.depth]); rintro σ ⟨hP, he⟩
    rw [(ha σ hP).2, (hb σ hP).2] at he
    refine ⟨ht, 0, EV.c0, ?_⟩
    have := hQ σ hP; rwa [if_neg he] at this

theorem B01_prod {s : Finset ℕ} {f : ℕ → ℤ} (h : ∀ i ∈ s, B01 (f i)) : B01 (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => right; simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

variable (cx : Cx) (Δ' d : ℕ)

noncomputable def adjZ (i j : ℕ) : ℤ := if adjN cx.I i j then 1 else 0

noncomputable def eqZ (a b : ℕ) : ℤ := if a = b then 1 else 0

noncomputable def prf (t a b : ℕ) : ℤ :=
  1 - adjZ cx (v0L cx Δ' d a) (v0L cx Δ' d b) * eqZ (czf cx Δ' d t a) (czf cx Δ' d t b)
noncomputable def prpf (t : ℕ) : ℤ :=
  ∏ a ∈ Finset.range (CS cx Δ' d 2).card, ∏ b ∈ Finset.range (CS cx Δ' d 2).card, prf cx Δ' d t a b

theorem prf_01 (t a b : ℕ) : B01 (prf cx Δ' d t a b) :=
  ((B01.ite _).mul (B01.ite _)).one_sub

def SPrp (a : ℕ) : Prop := (35 ≤ a ∧ a ≤ 40) ∨ a = 55

theorem proper_ht {C D : ℕ} (hRm : Room cx C D) (σ0 : ℕ → ℤ) (hB0 : Base cx σ0) (t : ℕ)
    (h29 : σ0 29 = (CS cx Δ' d 2).card)
    (hl2 : Arr cx 21 (CS cx Δ' d 2).card (fun i => (atIn (CS cx Δ' d 2) i : ℤ)) σ0)
    (hcz : Arr cx 22 (CS cx Δ' d 2).card (fun i => (czf cx Δ' d t i : ℤ)) σ0) :
    SHT cx.W PROPER (· = σ0) (fun σ => Fr σ0 (SPrp) σ ∧ σ 55 = prpf cx Δ' d t)
      (2 + forCost (CS cx Δ' d 2).card 1 (forCost (CS cx Δ' d 2).card 1 78)) := by
  have hZ := cx.Z_eq; have hnL := cx.n_le_L
  have hR := hRm.roomA; unfold RoomA at hR
  have hc := CS_card_le cx Δ' d 2
  set nv := (CS cx Δ' d 2).card with hnv
  let P : (ℕ → ℤ) → Prop := fun σ => Fr σ0 SPrp σ
  have hfr : ∀ σ, P σ → ∀ a, a < 35 ∨ cx.Z ≤ a → σ a = σ0 a :=
    fun σ h a ha => h a (by unfold SPrp; omega)
  have hBP : ∀ σ, P σ → Base cx σ := fun σ h => h.base hB0 (fun a ha => by unfold Wr SPrp at *; omega)
  have hPu : ∀ σ a (z : ℤ), SPrp a → P σ → P (Function.update σ a z) := fun σ a z ha h => h.upd ha z
  let row : ℕ → ℤ := fun a => ∏ b ∈ Finset.range nv, prf cx Δ' d t a b
  let acc : ℕ → ℤ := fun a => ∏ a' ∈ Finset.range a, row a'
  have hacc01 : ∀ a, B01 (acc a) := fun a => B01_prod fun i _ => B01_prod fun j _ => prf_01 cx Δ' d t i j
  refine SHT.seq (R := fun σ => P σ ∧ σ 55 = acc 0) (SHT.asgV (by simp [Ex.depth]) ?_) ?_
  · rintro σ rfl; exact ⟨by norm_num, 1, EV.c1 (by omega), hPu _ 55 1 (Or.inr rfl) Fr.rfl', by simp [acc]⟩
  refine ((foldS_ht (W := cx.W) (i := 35) (r := 55) (hi := .v 29) (B := St.forL 36 (.v 29) PRPB)
    (Tb := forCost nv 1 78) nv P acc (by norm_num) (by norm_num) (by simp [Ex.depth]) (by omega)
    (fun σ z h => hPu σ 35 z (Or.inl (by norm_num)) h)
    (fun σ h => ⟨by norm_num [Ex.ok], by simp [Ex.eval, hfr σ h 29 (Or.inl (by norm_num)), h29]⟩) ?_).mono
    (fun σ h => h) (fun σ h => ⟨h.1.1, by rw [h.1.2]; rfl⟩) le_rfl)
  intro a ha
  let acc' : ℕ → ℤ := fun b => acc a * ∏ b' ∈ Finset.range b, prf cx Δ' d t a b'
  have hacc'01 : ∀ b, B01 (acc' b) := fun b => (hacc01 a).mul (B01_prod fun j _ => prf_01 cx Δ' d t a j)
  refine (foldS_ht (W := cx.W) (i := 36) (r := 55) (hi := .v 29) (B := PRPB) (Tb := 78) nv
    (fun σ => P σ ∧ σ 35 = a) acc' (by norm_num) (by norm_num) (by simp [Ex.depth]) (by omega)
    (fun σ z h => ⟨hPu σ 36 z (Or.inl (by norm_num)) h.1, by rw [upd_ne (by norm_num)]; exact h.2⟩)
    (fun σ h => ⟨by norm_num [Ex.ok], by simp [Ex.eval, hfr σ h.1 29 (Or.inl (by norm_num)), h29]⟩) ?_).mono
    (fun σ h => ⟨⟨h.1.1, h.2⟩, by rw [h.1.2]; simp [acc']⟩)
    (fun σ h => ⟨⟨h.1.1.1, by rw [h.1.2]; simp only [acc', acc, Finset.prod_range_succ]; rfl⟩, h.1.1.2⟩) le_rfl
  intro b hb
  apply SHT.pin
  rintro σ1 ⟨⟨⟨hP, h35⟩, h55⟩, h36⟩
  have hB := hBP σ1 hP
  have hua := atIn_lt cx Δ' d 2 ha
  have hub := atIn_lt cx Δ' d 2 hb
  have e38 : EV cx.W σ1 (RA 21 35) (v0L cx Δ' d a : ℕ) :=
    EV_RA hB (by norm_num) h35 (by unfold Cx.ar; omega)
      ((hfr σ1 hP _ (Or.inr (by unfold Cx.ar; omega))).trans (hl2 a ha))
  obtain ⟨σ2, hσ2⟩ : ∃ σ2, σ2 = Function.update σ1 38 (v0L cx Δ' d a : ℕ) := ⟨_, rfl⟩
  have t1 : SHT cx.W (.asg 38 (RA 21 35)) (· = σ1) (· = σ2) 9 := by
    apply SHT.asgV (by simp [RA_depth]); rintro σ rfl; exact ⟨by norm_num, _, e38, hσ2.symm⟩
  have hP2 : P σ2 := hσ2 ▸ hPu σ1 38 _ (Or.inl (by norm_num)) hP
  have e39 : EV cx.W σ2 (RA 21 36) (v0L cx Δ' d b : ℕ) :=
    EV_RA (hBP σ2 hP2) (by norm_num) (by rw [hσ2, upd_ne (by norm_num)]; exact h36) (by unfold Cx.ar; omega)
      ((hfr σ2 hP2 _ (Or.inr (by unfold Cx.ar; omega))).trans (hl2 b hb))
  obtain ⟨σ3, hσ3⟩ : ∃ σ3, σ3 = Function.update σ2 39 (v0L cx Δ' d b : ℕ) := ⟨_, rfl⟩
  have t2 : SHT cx.W (.asg 39 (RA 21 36)) (· = σ2) (· = σ3) 9 := by
    apply SHT.asgV (by simp [RA_depth]); rintro σ rfl; exact ⟨by norm_num, _, e39, hσ3.symm⟩
  have hP3 : P σ3 := hσ3 ▸ hPu σ2 39 _ (Or.inl (by norm_num)) hP2
  have hB3 := hBP σ3 hP3
  have g3 : ∀ x, x ≠ 38 → x ≠ 39 → σ3 x = σ1 x := fun x h1 h2 => by
    rw [hσ3, upd_ne h2, hσ2, upd_ne h1]
  obtain ⟨σ4, hσ4⟩ : ∃ σ4, σ4 = Function.update σ3 40 (eqZ (czf cx Δ' d t a) (czf cx Δ' d t b)) := ⟨_, rfl⟩
  have t3 : SHT cx.W (EQT 40 (RA 22 35) (RA 22 36)) (· = σ3) (· = σ4) 42 := by
    refine (eqt_ht (x := (czf cx Δ' d t a : ℤ)) (y := (czf cx Δ' d t b : ℤ)) (by norm_num)
      (by simp [RA_depth]) (by simp [RA_depth]) (by omega)
      (fun σ h => h ▸ EV_RA hB3 (by norm_num) (by rw [g3 35 (by norm_num) (by norm_num)]; exact h35)
        (by unfold Cx.ar; omega) ((hfr σ3 hP3 _ (Or.inr (by unfold Cx.ar; omega))).trans (hcz a ha)))
      (fun σ h => h ▸ EV_RA hB3 (by norm_num) (by rw [g3 36 (by norm_num) (by norm_num)]; exact h36)
        (by unfold Cx.ar; omega) ((hfr σ3 hP3 _ (Or.inr (by unfold Cx.ar; omega))).trans (hcz b hb)))
      (fun σ h => by rw [h, hσ4]; congr 1; unfold eqZ; split_ifs <;> simp_all)).cost_le (by simp [RA, AR, Ex.size])
  have hP4 : P σ4 := hσ4 ▸ hPu σ3 40 _ (Or.inl (by norm_num)) hP3
  have hB4 := hBP σ4 hP4
  have g4 : ∀ x, x ≠ 38 → x ≠ 39 → x ≠ 40 → σ4 x = σ1 x := fun x h1 h2 h3 => by
    rw [hσ4, upd_ne h3, g3 x h1 h2]
  have eadj : EV cx.W σ4 (ADJ 38 39) (adjZ cx (v0L cx Δ' d a) (v0L cx Δ' d b)) :=
    EV_ADJ hB4 38 39 _ _ (by norm_num) (by rw [hσ4, upd_ne (by norm_num), hσ3, upd_ne (by norm_num), hσ2,
      Function.update_self]) (by rw [hσ4, upd_ne (by norm_num), hσ3, Function.update_self]) hua hub
      (by omega)
  have e40 : EV cx.W σ4 (.v 40) (eqZ (czf cx Δ' d t a) (czf cx Δ' d t b)) :=
    EV.v (by norm_num) (by rw [hσ4, Function.update_self])
  have hpf := prf_01 cx Δ' d t a b
  have t4 : SHT cx.W (.asg 55 (.mul (.v 55) (.sub (.c 1) (.mul (ADJ 38 39) (.v 40))))) (· = σ4)
      (fun σ => ((P σ ∧ σ 35 = a) ∧ σ 55 = acc' (b + 1)) ∧ σ 36 = b) 18 := by
    refine (SHT.asgV (by simp [ADJ, Ex.depth]) ?_).cost_le (by simp [ADJ, Ex.size])
    intro σ hσ; rw [hσ]
    have hm : EV cx.W σ4 (.mul (ADJ 38 39) (.v 40)) (adjZ cx (v0L cx Δ' d a) (v0L cx Δ' d b) *
        eqZ (czf cx Δ' d t a) (czf cx Δ' d t b)) :=
      EV.mul eadj e40 (B01.nab ((B01.ite _).mul (B01.ite _)) (by omega))
    have hs := EV.sub (EV.c1 (W := cx.W) (σ := σ4) (by omega)) hm (B01.nab hpf (by omega))
    refine ⟨by norm_num, acc' (b + 1), (EV.mul (EV.v (z := acc' b) (by norm_num)
      ((g4 55 (by norm_num) (by norm_num) (by norm_num)).trans h55)) hs ?_).eq ?_, ?_⟩
    · have : acc' b * (1 - adjZ cx (v0L cx Δ' d a) (v0L cx Δ' d b) * eqZ (czf cx Δ' d t a) (czf cx Δ' d t b))
          = acc' (b + 1) := by simp only [acc', Finset.prod_range_succ, prf]; ring
      rw [this]; exact B01.nab (hacc'01 _) (by omega)
    · simp only [acc', Finset.prod_range_succ, prf]; ring
    · refine ⟨⟨⟨hPu σ4 55 _ (Or.inr rfl) hP4, ?_⟩, Function.update_self _ _ _⟩, ?_⟩
      · rw [upd_ne (by norm_num), g4 35 (by norm_num) (by norm_num) (by norm_num)]; exact h35
      · rw [upd_ne (by norm_num), g4 36 (by norm_num) (by norm_num) (by norm_num)]; exact h36
  simp only [PRPB, St.seqs]
  exact (SHT.seq t1 (SHT.seq t2 (SHT.seq t3 t4))).cost_le (by norm_num)

noncomputable def rgf (t e i : ℕ) : ℤ :=
  1 - adjZ cx (v0L cx Δ' d i) (own cx.I e) * eqZ (czf cx Δ' d t i) (val cx.I e)

noncomputable def rff (t e : ℕ) : ℤ := ∏ i ∈ Finset.range (CS cx Δ' d 2).card, rgf cx Δ' d t e i

theorem rgf_01 (t e i : ℕ) : B01 (rgf cx Δ' d t e i) := ((B01.ite _).mul (B01.ite _)).one_sub
theorem rff_01 (t e : ℕ) : B01 (rff cx Δ' d t e) := B01_prod fun i _ => rgf_01 cx Δ' d t e i

def SInr (a : ℕ) : Prop := (35 ≤ a ∧ a ≤ 41) ∨ Sl cx 24 a

theorem inr_ht {C D : ℕ} (hRm : Room cx C D) (σ0 : ℕ → ℤ) (hB0 : Base cx σ0) (t : ℕ)
    (h23 : σ0 23 = NE cx.I) (h29 : σ0 29 = (CS cx Δ' d 2).card)
    (hl2 : Arr cx 21 (CS cx Δ' d 2).card (fun i => (atIn (CS cx Δ' d 2) i : ℤ)) σ0)
    (hcz : Arr cx 22 (CS cx Δ' d 2).card (fun i => (czf cx Δ' d t i : ℤ)) σ0)
    (hown : ∀ e < NE cx.I, σ0 (cx.ar 11 e) = own cx.I e)
    (hcol : ∀ e < NE cx.I, σ0 (cx.ar 12 e) = val cx.I e) :
    SHT cx.W INR (· = σ0) (fun σ => Fr σ0 (SInr cx) σ ∧ Arr cx 24 (NE cx.I) (rff cx Δ' d t) σ)
      (forCost (NE cx.I) 1 (2 + (9 + forCost (CS cx Δ' d 2).card 1 69) + 9)) := by
  have hZ := cx.Z_eq; have hnL := cx.n_le_L; have hNE := cx.NE_le
  have hR := hRm.roomA; unfold RoomA at hR
  have hc := CS_card_le cx Δ' d 2
  set nv := (CS cx Δ' d 2).card with hnv
  let Q : (ℕ → ℤ) → Prop := fun σ => Fr σ0 (SInr cx) σ
  have hSw : ∀ a, SInr cx a → Wr cx a := fun a h => by
    rcases h with h | h
    · unfold Wr; omega
    · exact Sl_wr cx h
  have hfr : ∀ σ, Q σ → ∀ a, a < 35 ∨ (cx.Z ≤ a ∧ a < cx.ar 24 0) → σ a = σ0 a :=
    fun σ h a ha => h a (by unfold SInr Sl Cx.ar; unfold Cx.ar at ha; omega)
  have hBQ : ∀ σ, Q σ → Base cx σ := fun σ h => h.base hB0 hSw
  refine (fill_ht (cx := cx) (i := 35) (r := 41) (j := 24) (Hi := .v 23) (TB := 2 + (9 + forCost nv 1 69))
    (NE cx.I) Q (rff cx Δ' d t) (by norm_num) (by norm_num) (by norm_num) (by simp [Ex.depth]) (by omega)
    (by omega) (by unfold Cx.ar; omega) (fun σ z h => h.upd (Or.inl (by norm_num)) z)
    (fun σ z k hk h => h.upd (Or.inr (Sl_ar cx (by omega))) z) hBQ
    (fun σ h => ⟨by norm_num [Ex.ok], by simp [Ex.eval, hfr σ h 23 (Or.inl (by norm_num)), h23]⟩) ?_).mono
    (fun σ h => h ▸ Fr.rfl') (fun σ h => h.1) (by simp [AR, Ex.size])
  intro e he
  apply SHT.pin
  rintro σ1 ⟨⟨hQ, hA⟩, h35⟩
  have hoe := own_lt cx.I e he
  let P' : (ℕ → ℤ) → Prop := fun σ => ((Q σ ∧ Arr cx 24 e (rff cx Δ' d t) σ) ∧ σ 35 = e) ∧ σ 38 = own cx.I e
  have hP'u : ∀ σ a (z : ℤ), 36 ≤ a → a ≤ 41 → a ≠ 38 → P' σ → P' (Function.update σ a z) :=
    fun σ a z h1 h2 h3 h => ⟨⟨⟨h.1.1.1.upd (Or.inl (by omega)) z, h.1.1.2.upd (fun i hi => by unfold Cx.ar; omega) z⟩,
      by rw [upd_ne (by omega)]; exact h.1.2⟩, by rw [upd_ne (Ne.symm h3)]; exact h.2⟩
  let acc : ℕ → ℤ := fun i => ∏ i' ∈ Finset.range i, rgf cx Δ' d t e i'
  have s1a : SHT cx.W (.asg 41 (.c 1)) (· = σ1) (fun σ => σ = Function.update σ1 41 1) 2 := by
    apply SHT.asgV (by simp [Ex.depth]); rintro σ rfl; exact ⟨by norm_num, 1, EV.c1 (by omega), rfl⟩
  have s1 : SHT cx.W (.asg 38 (RA 11 35)) (fun σ => σ = Function.update σ1 41 1)
      (fun σ => P' σ ∧ σ 41 = acc 0) 9 := by
    apply SHT.asgV (by simp [RA_depth])
    · rintro σ rfl
      have hB := hBQ _ (hQ.upd (a := 41) (Or.inl (by norm_num)) 1)
      refine ⟨by norm_num, own cx.I e, EV_RA hB (by norm_num) (by rw [upd_ne (by norm_num)]; exact h35)
        (by unfold Cx.ar; omega) ((hfr _ (hQ.upd (a := 41) (Or.inl (by norm_num)) 1) _
          (Or.inr ⟨by unfold Cx.ar; omega, by unfold Cx.ar; omega⟩)).trans (hown e he)), ?_, ?_⟩
      · refine ⟨⟨⟨(hQ.upd (a := 41) (Or.inl (by norm_num)) 1).upd (Or.inl (by norm_num)) _,
          (hA.upd (fun i hi => by unfold Cx.ar; omega) _).upd (fun i hi => by unfold Cx.ar; omega) _⟩, ?_⟩,
          Function.update_self _ _ _⟩
        rw [upd_ne (by norm_num), upd_ne (by norm_num)]; exact h35
      · rw [upd_ne (by norm_num), Function.update_self]; simp [acc]
  have s2 := foldS_ht (W := cx.W) (i := 36) (r := 41) (hi := .v 29) (B := INRB) (Tb := 69) nv P' acc
    (by norm_num) (by norm_num) (by simp [Ex.depth]) (by omega) (fun σ z h => hP'u σ 36 z le_rfl (by norm_num)
      (by norm_num) h)
    (fun σ h => ⟨by norm_num [Ex.ok], by simp [Ex.eval, hfr σ h.1.1.1 29 (Or.inl (by norm_num)), h29]⟩)
    (by
      intro i hi
      apply SHT.pin
      rintro σ2 ⟨⟨hP, h41⟩, h36⟩
      have hB := hBQ σ2 hP.1.1.1
      have hui := atIn_lt cx Δ' d 2 hi
      have e39 : EV cx.W σ2 (RA 21 36) (v0L cx Δ' d i : ℕ) :=
        EV_RA hB (by norm_num) h36 (by unfold Cx.ar; omega)
          ((hfr σ2 hP.1.1.1 _ (Or.inr ⟨by unfold Cx.ar; omega, by unfold Cx.ar; omega⟩)).trans (hl2 i hi))
      obtain ⟨σ3, hσ3⟩ : ∃ σ3, σ3 = Function.update σ2 39 (v0L cx Δ' d i : ℕ) := ⟨_, rfl⟩
      have t1 : SHT cx.W (.asg 39 (RA 21 36)) (· = σ2) (· = σ3) 9 := by
        apply SHT.asgV (by simp [RA_depth]); rintro σ rfl; exact ⟨by norm_num, _, e39, hσ3.symm⟩
      have hP3 : P' σ3 := hσ3 ▸ hP'u σ2 39 _ (by norm_num) (by norm_num) (by norm_num) hP
      have hB3 := hBQ σ3 hP3.1.1.1
      obtain ⟨σ4, hσ4⟩ : ∃ σ4, σ4 = Function.update σ3 40 (eqZ (czf cx Δ' d t i) (val cx.I e)) := ⟨_, rfl⟩
      have t2 : SHT cx.W (EQT 40 (RA 22 36) (RA 12 35)) (· = σ3) (· = σ4) 42 := by
        refine (eqt_ht (x := (czf cx Δ' d t i : ℤ)) (y := (val cx.I e : ℤ)) (by norm_num)
          (by simp [RA_depth]) (by simp [RA_depth]) (by omega)
          (fun σ h => h ▸ EV_RA hB3 (by norm_num) (by rw [hσ3, upd_ne (by norm_num)]; exact h36)
            (by unfold Cx.ar; omega) ((hfr σ3 hP3.1.1.1 _ (Or.inr ⟨by unfold Cx.ar; omega,
              by unfold Cx.ar; omega⟩)).trans (hcz i hi)))
          (fun σ h => h ▸ EV_RA hB3 (by norm_num) hP3.1.2 (by unfold Cx.ar; omega)
            ((hfr σ3 hP3.1.1.1 _ (Or.inr ⟨by unfold Cx.ar; omega, by unfold Cx.ar; omega⟩)).trans (hcol e he)))
          (fun σ h => by rw [h, hσ4]; congr 1; unfold eqZ; split_ifs <;> simp_all)).cost_le
          (by simp [RA, AR, Ex.size])
      have hP4 : P' σ4 := hσ4 ▸ hP'u σ3 40 _ (by norm_num) (by norm_num) (by norm_num) hP3
      have hB4 := hBQ σ4 hP4.1.1.1
      have g4 : ∀ x, x ≠ 39 → x ≠ 40 → σ4 x = σ2 x := fun x h1 h2 => by rw [hσ4, upd_ne h2, hσ3, upd_ne h1]
      have eadj : EV cx.W σ4 (ADJ 39 38) (adjZ cx (v0L cx Δ' d i) (own cx.I e)) :=
        EV_ADJ hB4 39 38 _ _ (by norm_num) (by rw [hσ4, upd_ne (by norm_num), hσ3, Function.update_self])
          (by rw [g4 38 (by norm_num) (by norm_num)]; exact hP.2) hui hoe (by omega)
      have e40 : EV cx.W σ4 (.v 40) (eqZ (czf cx Δ' d t i) (val cx.I e)) :=
        EV.v (by norm_num) (by rw [hσ4, Function.update_self])
      have t3 : SHT cx.W (.asg 41 (.mul (.v 41) (.sub (.c 1) (.mul (ADJ 39 38) (.v 40))))) (· = σ4)
          (fun σ => (P' σ ∧ σ 41 = acc (i + 1)) ∧ σ 36 = i) 18 := by
        refine (SHT.asgV (by simp [ADJ, Ex.depth]) ?_).cost_le (by simp [ADJ, Ex.size])
        intro σ hσ; rw [hσ]
        have hm := EV.mul eadj e40 (B01.nab ((B01.ite _).mul (B01.ite _)) (by omega))
        have hs := EV.sub (EV.c1 (W := cx.W) (σ := σ4) (by omega)) hm (B01.nab (rgf_01 cx Δ' d t e i) (by omega))
        have hacc : ∀ k, B01 (acc k) := fun k => B01_prod fun j _ => rgf_01 cx Δ' d t e j
        refine ⟨by norm_num, acc (i + 1), (EV.mul (EV.v (z := acc i) (by norm_num)
          ((g4 41 (by norm_num) (by norm_num)).trans h41)) hs ?_).eq ?_, ?_⟩
        · have : acc i * (1 - adjZ cx (v0L cx Δ' d i) (own cx.I e) * eqZ (czf cx Δ' d t i) (val cx.I e)) =
              acc (i + 1) := by simp only [acc, Finset.prod_range_succ, rgf]
          rw [this]; exact B01.nab (hacc _) (by omega)
        · simp only [acc, Finset.prod_range_succ, rgf]
        · exact ⟨⟨hP'u σ4 41 _ (by norm_num) (by norm_num) (by norm_num) hP4, Function.update_self _ _ _⟩,
            by rw [upd_ne (by norm_num), g4 36 (by norm_num) (by norm_num)]; exact h36⟩
      simp only [INRB, St.seqs]
      exact (SHT.seq t1 (SHT.seq t2 t3)).cost_le (by norm_num))
  have s2' : SHT cx.W (St.forL 36 (.v 29) INRB) (fun σ => P' σ ∧ σ 41 = acc 0)
      (fun σ => (Q σ ∧ Arr cx 24 e (rff cx Δ' d t) σ ∧ σ 41 = rff cx Δ' d t e) ∧ σ 35 = e)
      (forCost nv 1 69) := by
    refine s2.mono (fun σ h => h) ?_ (by simp [Ex.size])
    rintro σ ⟨⟨hP, h41⟩, _⟩
    exact ⟨⟨hP.1.1.1, hP.1.1.2, by rw [h41]; rfl⟩, hP.1.2⟩
  simp only [St.seqs]
  exact (SHT.seq s1a (SHT.seq s1 s2')).cost_le (le_of_eq (by ring))

noncomputable def cntf (t v : ℕ) : ℤ := ∑ e ∈ Finset.range (NE cx.I), eqZ (own cx.I e) v * rff cx Δ' d t e

noncomputable def okf (t v : ℕ) : ℤ := if clsf cx Δ' d v = 2 then 1 else if 1 ≤ cntf cx Δ' d t v then 1 else 0

def SNe (a : ℕ) : Prop := (35 ≤ a ∧ a ≤ 41) ∨ a = 55

noncomputable def NEc (N : ℕ) : ℕ := 8 + 1 + ((1 + 8 + (0 + (8 + forCost N 1 41) + 2)) + (8 + forCost N 1 41) + 2)

theorem nonemp_ht {C D : ℕ} (hRm : Room cx C D) (σ0 : ℕ → ℤ) (hB0 : Base cx σ0) (t : ℕ) (s0 : ℤ)
    (h55 : σ0 55 = s0) (hs0 : B01 s0) (h23 : σ0 23 = NE cx.I)
    (hcls : Arr cx 5 cx.I.n (clsf cx Δ' d) σ0)
    (hown : ∀ e < NE cx.I, σ0 (cx.ar 11 e) = own cx.I e)
    (hrf : Arr cx 24 (NE cx.I) (rff cx Δ' d t) σ0) :
    SHT cx.W NONEMP (· = σ0)
      (fun σ => Fr σ0 SNe σ ∧ σ 55 = s0 * ∏ v ∈ Finset.range cx.I.n, okf cx Δ' d t v)
      (forCost cx.I.n 1 (NEc (NE cx.I))) := by
  have hZ := cx.Z_eq; have hnL := cx.n_le_L; have hNE := cx.NE_le
  have hR := hRm.roomA; unfold RoomA at hR
  let P : (ℕ → ℤ) → Prop := fun σ => Fr σ0 SNe σ
  have hfr : ∀ σ, P σ → ∀ a, a < 35 ∨ cx.Z ≤ a → σ a = σ0 a :=
    fun σ h a ha => h a (by unfold SNe; omega)
  have hBP : ∀ σ, P σ → Base cx σ := fun σ h => h.base hB0 (fun a ha => by unfold Wr SNe at *; omega)
  let acc : ℕ → ℤ := fun v => s0 * ∏ v' ∈ Finset.range v, okf cx Δ' d t v'
  have hok01 : ∀ v, B01 (okf cx Δ' d t v) := fun v => by
    unfold okf; split_ifs
    · right; rfl
    · right; rfl
    · left; rfl
  have hacc01 : ∀ v, B01 (acc v) := fun v => hs0.mul (B01_prod fun i _ => hok01 i)
  refine (foldS_ht (W := cx.W) (i := 35) (r := 55) (hi := .v 21) (Tb := NEc (NE cx.I)) cx.I.n P acc
    (by norm_num) (by norm_num) (by simp [Ex.depth]) (by omega)
    (fun σ z h => h.upd (Or.inl (by norm_num)) z)
    (fun σ h => ⟨by norm_num [Ex.ok], by simp [Ex.eval, (hBP σ h).h21]⟩) ?_).mono
    (fun σ h => ⟨h ▸ Fr.rfl', by rw [h, h55]; simp [acc]⟩) (fun σ h => h.1) (by simp [Ex.size])
  intro v hv
  apply SHT.pin
  rintro σ1 ⟨⟨hP, h55'⟩, h35⟩
  have hB := hBP σ1 hP
  have ea : EV cx.W σ1 (RA 5 35) (clsf cx Δ' d v) :=
    EV_RA hB (by norm_num) h35 (by unfold Cx.ar; omega) ((hfr σ1 hP _ (Or.inr (by unfold Cx.ar; omega))).trans
      (hcls v hv))
  have eb : EV cx.W σ1 (.c 2) 2 := EV.c (by rw [show (2:ℤ).natAbs = 2 from rfl]; omega)
  refine (SHT.ifEq (T1 := 0) (T2 := 8 + forCost (NE cx.I) 1 41) (by simp [RA_depth]) (by simp [Ex.depth])
    (by rintro σ rfl; exact ⟨ea.1, eb.1⟩) ?_ ?_).cost_le (by simp [NEc, RA, AR, Ex.size])
  · apply (SHT.skip _).mono _ (fun _ h => h) le_rfl
    rintro σ ⟨rfl, he⟩
    rw [ea.2, eb.2] at he
    refine ⟨⟨hP, ?_⟩, h35⟩
    rw [h55']; simp only [acc, Finset.prod_range_succ]; unfold okf; rw [if_pos he]; ring
  · refine SHT.pin ?_
    rintro σ2 ⟨hσ2, hne⟩
    rw [hσ2] at hne ⊢
    rw [ea.2, eb.2] at hne
    let acc2 : ℕ → ℤ := fun e => ∑ e' ∈ Finset.range e, eqZ (own cx.I e') v * rff cx Δ' d t e'
    have hb2 : ∀ e ≤ NE cx.I, 0 ≤ acc2 e ∧ acc2 e ≤ e := fun e he =>
      sum_01_le (k := NE cx.I) _ (fun i _ => (B01.ite _).mul (rff_01 cx Δ' d t i)) e he
    let P2 : (ℕ → ℤ) → Prop := fun σ => (P σ ∧ σ 55 = acc v) ∧ σ 35 = v
    have hP2u : ∀ σ a (z : ℤ), 36 ≤ a → a ≤ 41 → P2 σ → P2 (Function.update σ a z) :=
      fun σ a z h1 h2 h => ⟨⟨h.1.1.upd (Or.inl (by omega)) z, by rw [upd_ne (by omega)]; exact h.1.2⟩,
        by rw [upd_ne (by omega)]; exact h.2⟩
    have s1 : SHT cx.W (.asg 41 (.c 0)) (· = σ1) (fun σ => P2 σ ∧ σ 41 = acc2 0) 2 := by
      apply SHT.asgV (by simp [Ex.depth]); rintro σ rfl
      exact ⟨by norm_num, 0, EV.c0, hP2u _ 41 0 (by norm_num) le_rfl ⟨⟨hP, h55'⟩, h35⟩, by simp [acc2]⟩
    have s2 := foldS_ht (W := cx.W) (i := 36) (r := 41) (hi := .v 23) (B := NEB) (Tb := 41) (NE cx.I) P2 acc2
      (by norm_num) (by norm_num) (by simp [Ex.depth]) (by omega)
      (fun σ z h => hP2u σ 36 z le_rfl (by norm_num) h)
      (fun σ h => ⟨by norm_num [Ex.ok], by simp [Ex.eval, hfr σ h.1.1 23 (Or.inl (by norm_num)), h23]⟩)
      (by
        intro e he
        apply SHT.pin
        rintro σ3 ⟨⟨hP3, h41⟩, h36⟩
        have hB3 := hBP σ3 hP3.1.1
        obtain ⟨σ4, hσ4⟩ : ∃ σ4, σ4 = Function.update σ3 40 (eqZ (own cx.I e) v) := ⟨_, rfl⟩
        have t1 : SHT cx.W (EQT 40 (RA 11 36) (.v 35)) (· = σ3) (· = σ4) 28 := by
          refine (eqt_ht (x := (own cx.I e : ℤ)) (y := (v : ℤ)) (by norm_num)
            (by simp [RA_depth]) (by simp [Ex.depth]) (by omega)
            (fun σ h => h ▸ EV_RA hB3 (by norm_num) h36 (by unfold Cx.ar; omega)
              ((hfr σ3 hP3.1.1 _ (Or.inr (by unfold Cx.ar; omega))).trans (hown e he)))
            (fun σ h => h ▸ EV.v (by norm_num) hP3.2)
            (fun σ h => by rw [h, hσ4]; congr 1; unfold eqZ; split_ifs <;> simp_all)).cost_le
            (by simp [RA, AR, Ex.size])
        have hP4 : P2 σ4 := hσ4 ▸ hP2u σ3 40 _ (by norm_num) (by norm_num) hP3
        have hB4 := hBP σ4 hP4.1.1
        have t2 : SHT cx.W (.asg 41 (.add (.v 41) (.mul (.v 40) (RA 24 36)))) (· = σ4)
            (fun σ => (P2 σ ∧ σ 41 = acc2 (e + 1)) ∧ σ 36 = e) 13 := by
          refine (SHT.asgV (by simp [RA_depth, Ex.depth]) ?_).cost_le (by simp [RA, AR, Ex.size])
          intro σ hσ; rw [hσ]
          have er : EV cx.W σ4 (RA 24 36) (rff cx Δ' d t e) :=
            EV_RA hB4 (by norm_num) (by rw [hσ4, upd_ne (by norm_num)]; exact h36) (by unfold Cx.ar; omega)
              ((hfr σ4 hP4.1.1 _ (Or.inr (by unfold Cx.ar; omega))).trans (hrf e he))
          have em := EV.mul (EV.v (W := cx.W) (σ := σ4) (r := 40) (z := eqZ (own cx.I e) v) (by norm_num)
            (by rw [hσ4, Function.update_self])) er
            (B01.nab (show B01 (eqZ (own cx.I e) v * rff cx Δ' d t e) from (B01.ite _).mul (rff_01 cx Δ' d t e))
              (by omega))
          have hb := hb2 (e + 1) (by omega)
          refine ⟨by norm_num, acc2 (e + 1), (EV.add (EV.v (z := acc2 e) (by norm_num)
            (by rw [hσ4, upd_ne (by norm_num)]; exact h41)) em ?_).eq ?_, ?_⟩
          · have : acc2 e + eqZ (own cx.I e) v * rff cx Δ' d t e = acc2 (e + 1) := by
              simp only [acc2, Finset.sum_range_succ]
            rw [this]; exact nabN (B := e + 1) hb.1 hb.2 (by omega)
          · simp only [acc2, Finset.sum_range_succ]
          · exact ⟨⟨hP2u σ4 41 _ (by norm_num) le_rfl hP4, Function.update_self _ _ _⟩,
              by rw [upd_ne (by norm_num), hσ4, upd_ne (by norm_num)]; exact h36⟩
        simp only [NEB]
        exact (SHT.seq t1 t2).cost_le (by norm_num))
    have s3 : SHT cx.W (.ite (.c 1) (.v 41) .skip (.asg 55 (.c 0)))
        (fun σ => (P2 σ ∧ σ 41 = acc2 (NE cx.I)) ∧ σ 36 = NE cx.I)
        (fun σ => (P σ ∧ σ 55 = acc (v + 1)) ∧ σ 35 = v) 6 := by
      refine (SHT.ite (T1 := 0) (T2 := 2) (by simp [Ex.depth]) (by simp [Ex.depth])
        (fun σ _ => ⟨(EV.c1 (W := cx.W) (σ := σ) (by omega)).1, by norm_num [Ex.ok]⟩) ?_ ?_).cost_le
        (by simp [Ex.size])
      · apply (SHT.skip _).mono _ (fun _ h => h) le_rfl
        rintro σ ⟨⟨⟨hP2, h41⟩, _⟩, hle⟩
        simp only [Ex.eval, h41] at hle
        refine ⟨⟨hP2.1.1, ?_⟩, hP2.2⟩
        rw [hP2.1.2]; simp only [acc, Finset.prod_range_succ]; unfold okf
        rw [if_neg hne, if_pos (by exact hle)]; ring
      · apply SHT.asgV (by simp [Ex.depth])
        rintro σ ⟨⟨⟨hP2, h41⟩, _⟩, hle⟩
        simp only [Ex.eval, h41] at hle
        refine ⟨by norm_num, 0, EV.c0, ⟨⟨hP2.1.1.upd (Or.inr rfl) _, ?_⟩, by rw [upd_ne (by norm_num)]; exact hP2.2⟩⟩
        rw [Function.update_self]; simp only [acc, Finset.prod_range_succ]; unfold okf
        rw [if_neg hne, if_neg (by exact hle)]; ring
    simp only [St.seqs]
    exact (SHT.seq s1 (SHT.seq s2 s3)).cost_le (by simp only [Ex.size]; omega)

end KColoringFaster.ZB
end


