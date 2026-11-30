-- Prove2me | Definitions.hex_2b.hex_ac.Def_CommutativeRankNC_Approximation_L3_Top
-- name    : CommutativeRankNC_Approximation_L3_Top
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T14:55:33.192077+00:00
-- url     : https://prove2.me/theorems/2bac1779-3d92-5fec-9c49-c5a04cc904ae
-- title:
--   Uniform NC³ circuits computing the boosting iterate
-- statement:
--   Assembly of the full circuit program for fixed $k\ge1$: parsing, integer generators, constant tables, $T=T_k(N)$ boosting rounds and output encoding, laid out as one array program. It is proved that the program satisfies polynomial size bounds and depth $O(\log^3 N)$, hence gives a `BooleanNC 3` family, and that on input $\mathrm{enc}(B)$ it outputs the encoding of $s\cdot A_{T_k(N)}(B)$ for some rational $s\ne0$ (`circ_main`, given the output size-bound lemma).
-- source:
--   Lakhani–Mukhopadhyay, Approximating commutative rank of matrix spaces in NC, Section 5.3 (circuit implementation, pp. 23–24); infrastructure for the uniform-circuit construction behind Theorem 1.1

import Definitions.hex_b4.hex_7f.Def_CommutativeRankNC_Approximation_L3_RoundF
import Definitions.hex_9c.hex_68.Def_CommutativeRankNC_Approximation_L3_DenB
import Definitions.hex_74.hex_5f.Def_CommutativeRankNC_Approximation_L3_OutC
import Definitions.hex_fe.hex_d6.Def_CommutativeRankNC_Approximation_L3_ParseB
import Definitions.hex_0d.hex_16.Def_CommutativeRankNC_Approximation_L3_ParseC
import Definitions.hex_20.hex_9a.Def_CommutativeRankNC_Approximation_ConstC
import Definitions.hex_8b.hex_c0.Def_CommutativeRankNC_Approximation_UC_PrintB
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace Top
open Blk CS
def wP : E := .add .N (.c 1)
def eIdxE (i u v : E) : E := .add (.mul i (.mul .N .N)) (.add (.mul u .N) v)
def iOf (e : E) : E := .div e (.mul .N .N)
def uOf (e : E) : E := .mod (.div e .N) .N
def vOf (e : E) : E := .mod e .N
def rlR : E → BRef := fun _ => .ext 0 [.c 0]
def sgR : E → BRef := fun e => .ext 23 [iOf e, uOf e, vOf e]
def mgR : E → E → BRef := fun e b => .ext 24 [iOf e, uOf e, vOf e, b]
def dnR : E → E → BRef := fun e b => .ext 25 [iOf e, uOf e, vOf e, b]
def hDen : E := .add (CE.clogE Den.cubeE) (.c 1)
def denBlk (k : ℕ) : Block :=
  Den.denRoot Den.cubeE hDen (Round.wE k) (Round.lE k) wP rlR sgR mgR dnR
def BIR : E → E → E → E → E → BRef := fun i u v p b => .ext 27 (Den.denOutE (eIdxE i u v) p b)
def MOR : E → BRef := fun j => .ext 26 [j]
def NOR : E → BRef := fun j => .ext 5 [j]
def roundBlk (k : ℕ) : Block := Round.roundRoot k BIR MOR NOR
def yRef (k : ℕ) : Ref := .arr 28 (Round.roundOutE k (.v 0) (.v 1) (.v 2) (.v 3))
def yDecl (k : ℕ) : Decl := ⟨[.N, .N, .c 2, Round.wE k], .or (yRef k) (yRef k)⟩
def hOut (k : ℕ) : E := CE.clogE (.add (.mul (.mul .N .N) (Out.OE (Round.wE k))) (.add .N (.c 2)))
def nOneR : E → BRef := fun e => .ext 5 [e]
def YR : E → E → E → E → BRef := fun a b c d => .ext 29 [a, b, c, d]
def outBlk (k : ℕ) : Block := Out.outRoot (Round.wE k) (Round.lE k) (hOut k) nOneR YR
def decls (k : ℕ) : List Decl :=
  PA.parseDecls 0 wP ++ [(denBlk k).compile 27, (roundBlk k).compile 28, yDecl k,
    (outBlk k).compile 30, Out.outDecl 30 (Round.wE k) (hOut k)]
def prog (k : ℕ) : Prog := ⟨decls k, 31⟩
variable (k : ℕ)
theorem parse_len : (PA.parseDecls 0 wP).length = 27 := rfl
theorem decls_len : (prog k).decls.length = 32 := by
  simp [prog, decls, parse_len]
theorem placed : PA.Placed (prog k) 0 wP := fun i hi => by
  simp only [prog, decls, Nat.zero_add]
  rw [List.getElem?_append_left hi]
theorem get27 : (prog k).decls[27]? = some ((denBlk k).compile 27) := rfl
theorem get28 : (prog k).decls[28]? = some ((roundBlk k).compile 28) := rfl
theorem get29 : (prog k).decls[29]? = some (yDecl k) := rfl
theorem get30 : (prog k).decls[30]? = some ((outBlk k).compile 30) := rfl
theorem get31 : (prog k).decls[31]? = some (Out.outDecl 30 (Round.wE k) (hOut k)) := rfl
theorem g0 : (prog k).decls[0]? = some PA.dTRUE := PA.h0 (placed k)
theorem g5 : (prog k).decls[5]? = some (PA.dnOne 0) := PA.h5 (placed k)
theorem g23 : (prog k).decls[23]? = some (PA.dsgn 0) := PA.h23 (placed k)
theorem g24 : (prog k).decls[24]? = some (PA.dmag 0 wP) := PA.h24 (placed k)
theorem g25 : (prog k).decls[25]? = some (PA.dden 0 wP) := PA.h25 (placed k)
theorem g26 : (prog k).decls[26]? = some (PA.dmOneO 0) := PA.h26 (placed k)
variable (N : ℕ) (σ : List ℕ)
@[simp] theorem wP_eval : wP.eval N σ = N + 1 := rfl
@[simp] theorem cube_eval : Den.cubeE.eval N σ = N * (N * N) := rfl
@[simp] theorem hDen_eval : hDen.eval N σ = Nat.clog 2 (N * (N * N)) + 1 := by
  simp [hDen, E.eval]
@[simp] theorem wE_ev : (Round.wE k).eval N σ = Z.Wfun k N := Round.wE_eval k N σ
@[simp] theorem lE_ev : (Round.lE k).eval N σ = Nat.clog 2 (Z.Wfun k N) := by
  simp [Round.lE]
@[simp] theorem hOut_ev : (hOut k).eval N σ =
    Nat.clog 2 (N * N * (2 * Z.Wfun k N + 7) + (N + 2)) := by
  simp [hOut, Out.OE, E.eval]
@[simp] theorem eIdx_ev (i u v : E) : (eIdxE i u v).eval N σ =
    i.eval N σ * (N * N) + (u.eval N σ * N + v.eval N σ) := rfl
@[simp] theorem iOf_ev (e : E) : (iOf e).eval N σ = e.eval N σ / (N * N) := rfl
@[simp] theorem uOf_ev (e : E) : (uOf e).eval N σ = e.eval N σ / N % N := rfl
@[simp] theorem vOf_ev (e : E) : (vOf e).eval N σ = e.eval N σ % N := rfl
theorem slot_i {N i u v : ℕ} (hu : u < N) (hv : v < N) : (i * (N * N) + (u * N + v)) / (N * N) = i := by
  have h : u * N + v < N * N := by nlinarith
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by nlinarith : 0 < N * N), Nat.div_eq_of_lt h, Nat.zero_add]
theorem slot_u {N i u v : ℕ} (hu : u < N) (hv : v < N) : (i * (N * N) + (u * N + v)) / N % N = u := by
  have hN : 0 < N := by omega
  have : i * (N * N) + (u * N + v) = (i * N + u) * N + v := by ring
  rw [this, Nat.add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt hv, Nat.zero_add,
    Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hu]
theorem slot_v {N i u v : ℕ} (hv : v < N) : (i * (N * N) + (u * N + v)) % N = v := by
  have : i * (N * N) + (u * N + v) = v + N * (i * N + u) := by ring
  rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv]
theorem slot_lt {N i u v : ℕ} (hi : i < N) (hu : u < N) (hv : v < N) :
    i * (N * N) + (u * N + v) < N * (N * N) := by
  have h : u * N + v < N * N := by nlinarith
  nlinarith
theorem dec_i {N e : ℕ} (he : e < N * (N * N)) : e / (N * N) < N := by
  rw [Nat.div_lt_iff_lt_mul (by rcases Nat.eq_zero_or_pos N with h | h <;> simp_all <;> positivity)]
  linarith [Nat.mul_comm N (N * N)]
theorem dec_u {N e : ℕ} (he : e < N * (N * N)) : e / N % N < N := by
  have : 0 < N := by rcases Nat.eq_zero_or_pos N with h | h <;> simp_all
  exact Nat.mod_lt _ this
theorem dec_v {N e : ℕ} (he : e < N * (N * N)) : e % N < N := by
  have : 0 < N := by rcases Nat.eq_zero_or_pos N with h | h <;> simp_all
  exact Nat.mod_lt _ this
theorem rok_ext {P : Prog} {N self a : ℕ} {ctx : List (ℕ × Block)} {R : ℕ} {σ : List ℕ} {es : List E}
    {d : Decl} (hd : P.decls[a]? = some d) (ha : a < self)
    (h : List.Forall₂ (· < ·) (es.map (E.eval N σ)) (d.dimsN N)) :
    ROk P N self ctx R σ (.ext a es) :=
  ⟨ha, PA.lt_len_of hd, by rw [PA.declAt_of hd]; exact h⟩
@[simp] theorem refV_ext (P : Prog) (x : List Bool) (self : ℕ) (ctx : List (ℕ × Block)) (R : ℕ)
    (σ : List ℕ) (a : ℕ) (es : List E) :
    refV P x self ctx R σ (.ext a es) = val P x a (es.map (E.eval x.length σ)) := rfl
@[simp] theorem refD_ext (P : Prog) (N self : ℕ) (ctx : List (ℕ × Block)) (R : ℕ)
    (σ : List ℕ) (a : ℕ) (es : List E) :
    refD P N self ctx R σ (.ext a es) = dep P N a (es.map (E.eval N σ)) := rfl
end Top
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace Top
open Blk CS
theorem denTarget_true (S : ℕ) (rlv sgv : ℕ → Bool) (mgv dnv : ℕ → ℕ)
    (h : ∀ j, rlv j = false → mgv j = 0 ∧ dnv j = 1) (e : ℕ) :
    Den.denTarget S (fun _ => true) sgv mgv dnv e = Den.denTarget S rlv sgv mgv dnv e := by
  unfold Den.denTarget
  by_cases he : rlv e = true
  · simp only [he, if_true]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : rlv j = true
    · simp [hj]
    · simp [hj, (h j (by simpa using hj)).2]
  · simp [he, (h e (by simpa using he)).1]
theorem pow_mono_lt {a b : ℕ} (ha : a < 2 ^ b) : a < 2 ^ (b + 1) :=
  lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) (by omega))
theorem fa3 {N e : ℕ} (he : e < N * (N * N)) :
    List.Forall₂ (· < ·) [e / (N * N), e / N % N, e % N] [N, N, N] := by
  simp [dec_i he, dec_u he, dec_v he]
theorem fa4 {N e b : ℕ} (he : e < N * (N * N)) (hb : b < N + 1) :
    List.Forall₂ (· < ·) [e / (N * N), e / N % N, e % N, b] [N, N, N, N + 1] := by
  simp [dec_i he, dec_u he, dec_v he, hb]
theorem Wfun_ge (k N : ℕ) : (N + 2) ^ 2 ≤ Z.Wfun k N := by
  unfold Z.Wfun
  exact Nat.le_mul_of_pos_left _ (by positivity)
section
variable (k : ℕ) {n m : ℕ} (B : Fin m → QMatrix n)
theorem hm_le : m ≤ (encodeInput B).length := by have := Z.bsz_le B; omega
theorem hn_le : n ≤ (encodeInput B).length := by have := Z.bsz_le B; omega
theorem ent_bound (e : ℕ) :
    (Den.slotEnt B (encodeInput B).length e).num.natAbs < 2 ^ ((encodeInput B).length + 1) ∧ (Den.slotEnt B (encodeInput B).length e).den < 2 ^ ((encodeInput B).length + 1) := by
  unfold Den.slotEnt
  split_ifs with h
  · set i : Fin m := ⟨_, h.1⟩
    set u : Fin n := ⟨_, h.2.1⟩
    set v : Fin n := ⟨_, h.2.2⟩
    have h1 := Z.le_triple (fun i u v => (B i u v).num.natAbs.size + (B i u v).den.size) i u v
    have h2 := Z.bsz_le B
    have h3 : (B i u v).num.natAbs.size + (B i u v).den.size ≤ (encodeInput B).length := by
      simp only [Z.bsz] at h2; exact le_trans h1 (by omega)
    constructor
    · exact pow_mono_lt (lt_of_lt_of_le (Nat.lt_size_self _)
        (Nat.pow_le_pow_right (by norm_num) (by omega)))
    · exact pow_mono_lt (lt_of_lt_of_le (Nat.lt_size_self _)
        (Nat.pow_le_pow_right (by norm_num) (by omega)))
  · simp only [Rat.num_zero, Int.natAbs_zero, Rat.den_zero]
    exact ⟨by positivity, Nat.one_lt_two_pow (by omega)⟩
theorem entQ_eq (e : ℕ) :
    PA.entQ B (e / ((encodeInput B).length * (encodeInput B).length)) (e / (encodeInput B).length % (encodeInput B).length) (e % (encodeInput B).length) = Den.slotEnt B (encodeInput B).length e := rfl
theorem den_ok (i u v : ℕ) (hi : i < (encodeInput B).length) (hu : u < (encodeInput B).length) (hv : v < (encodeInput B).length) :
    (csv (fun p b => val (prog k) (encodeInput B) 27 (Den.denOut (i * ((encodeInput B).length * (encodeInput B).length) + (u * (encodeInput B).length + v)) p b))
        (Z.Wfun k (encodeInput B).length) : ℤ) ≡
      (if h : i < m ∧ u < n ∧ v < n then Z.Bint B ⟨i, h.1⟩ ⟨u, h.2.1⟩ ⟨v, h.2.2⟩ else 0)
      [ZMOD 2 ^ Z.Wfun k (encodeInput B).length] := by
  set N := (encodeInput B).length with hNdef
  have hW1 : N + 1 ≤ Z.Wfun k N := by have := Wfun_ge k N; nlinarith
  have hval := Den.den_val (prog k) (encodeInput B) 27 Den.cubeE hDen (Round.wE k) (Round.lE k) wP rlR sgR mgR dnR
    (N * (N * N)) (Nat.clog 2 (N * (N * N)) + 1) (Z.Wfun k N) (Nat.clog 2 (Z.Wfun k N)) (N + 1)
    (get27 k) (fun σ => cube_eval N σ) (fun σ => hDen_eval N σ) (fun σ => wE_ev k N σ)
    (fun σ => lE_ev k N σ) (fun σ => wP_eval N σ) (by omega)
    (le_trans (Nat.le_pow_clog (by norm_num) _) (Nat.pow_le_pow_right (by norm_num) (by omega)))
    (Nat.le_pow_clog (by norm_num) _) hW1 (by omega)
    (fun _ => true) (fun e => decide ((Den.slotEnt B N e).num < 0))
    (fun e => (Den.slotEnt B N e).num.natAbs) (fun e => (Den.slotEnt B N e).den)
    (fun e _ => (ent_bound B e).1) (fun e _ => (ent_bound B e).2)
    (fun ctx R σ ee _ => ⟨rok_ext (g0 k) (by norm_num) (by simp [PA.dimsN_TRUE, E.eval]),
      by simp only [rlR, refV_ext]; exact PA.vTRUE (placed k) (encodeInput B)⟩)
    (fun ctx R σ ee he => ⟨rok_ext (g23 k) (by norm_num)
        (by rw [PA.dimsN_sgn]; exact fa3 he),
      by
        simp only [sgR, refV_ext, List.map_cons, List.map_nil, iOf_ev, uOf_ev, vOf_ev]
        rw [Bool.eq_iff_iff, decide_eq_true_iff, ← entQ_eq]
        exact PA.val_sgn (placed k) B _ _ _ (dec_i he) (dec_u he) (dec_v he)⟩)
    (fun ctx R σ ee bb he hb => ⟨rok_ext (g24 k) (by norm_num)
        (by rw [PA.dimsN_mag]; exact fa4 he hb),
      by
        simp only [mgR, refV_ext, List.map_cons, List.map_nil, iOf_ev, uOf_ev, vOf_ev]
        rw [Bool.eq_iff_iff, ← entQ_eq]
        exact PA.val_mag (placed k) B _ _ _ _ (dec_i he) (dec_u he) (dec_v he) (by simpa using hb)⟩)
    (fun ctx R σ ee bb he hb => ⟨rok_ext (g25 k) (by norm_num)
        (by rw [PA.dimsN_den]; exact fa4 he hb),
      by
        simp only [dnR, refV_ext, List.map_cons, List.map_nil, iOf_ev, uOf_ev, vOf_ev]
        rw [Bool.eq_iff_iff, ← entQ_eq]
        exact PA.val_den (placed k) B _ _ _ _ (dec_i he) (dec_u he) (dec_v he) (by simpa using hb)⟩)
    (i * (N * N) + (u * N + v)) (slot_lt hi hu hv)
  refine hval.trans ?_
  rw [denTarget_true _ (Den.slotReal m n N)]
  · split_ifs with h
    · have := Den.den_bint B N (hm_le B) (hn_le B) ⟨i, h.1⟩ ⟨u, h.2.1⟩ ⟨v, h.2.2⟩
      rw [show N * (N * N) = N * N * N by ring]
      simp only at this
      rw [show i * (N * N) + (u * N + v) = i * (N * N) + u * N + v by ring, this]
    · unfold Den.denTarget Den.slotReal
      rw [slot_i hu hv, slot_u hu hv, slot_v hv]
      simp [h]
  · intro j hj
    unfold Den.slotReal at hj
    unfold Den.slotEnt
    rw [dif_neg (by simpa using hj)]
    simp
end
end Top
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace Top
open Blk CS
theorem yDecl_dimsN (k N : ℕ) : (yDecl k).dimsN N = [N, N, 2, Z.Wfun k N] := by
  simp [yDecl, Decl.dimsN, E.eval]
theorem y_inr (k N u v p b : ℕ) (hu : u < N) (hv : v < N) (hp : p < 2) (hb : b < Z.Wfun k N) :
    List.Forall₂ (· < ·) ((Round.roundOutE k (.v 0) (.v 1) (.v 2) (.v 3)).map (E.eval N [u, v, p, b]))
      (((roundBlk k).compile 28).dimsN N) := by
  rw [Round.roundOutE_eval]
  have := Round.round_out_inr k (prog k) N 28 BIR MOR NOR (get28 k) u v p b hu hv hp hb
  rw [PA.declAt_of (get28 k)] at this
  exact this
theorem y_val (k : ℕ) (x : List Bool) (u v p b : ℕ) (hu : u < x.length) (hv : v < x.length)
    (hp : p < 2) (hb : b < Z.Wfun k x.length) :
    val (prog k) x 29 [u, v, p, b] = val (prog k) x 28 (Round.roundOut k x.length u v p b) := by
  have hidx : List.Forall₂ (· < ·) [u, v, p, b] ((declAt (prog k) 29).dimsN x.length) := by
    rw [PA.declAt_of (get29 k), yDecl_dimsN]; simp [hu, hv, hp, hb]
  have hin := y_inr k x.length u v p b hu hv hp hb
  have hres : (yRef k).resolve (prog k) x.length 29
      (lin ((declAt (prog k) 29).dimsN x.length) [u, v, p, b]) [u, v, p, b] ≠ none := by
    rw [yRef, PA.resolve_arr (get28 k) hin (Or.inl (by norm_num))]; simp
  rw [val_unfold (prog k) x 29 _ (by rw [decls_len]; norm_num) ((indices_mem_iff _ _).2 hidx)]
  have hd : (declAt (prog k) 29).body = .or (yRef k) (yRef k) := by
    rw [PA.declAt_of (get29 k)]; rfl
  rw [hd, PA.bodyVal_or _ _ _ _ _ _ _ hres hres, yRef, PA.refVal_arr (get28 k) hin (Or.inl (by norm_num)),
    Bool.or_self, Round.roundOutE_eval]
  rfl
section
variable (k : ℕ) {n m : ℕ} (B : Fin m → QMatrix n)
def bibF (i u v p b : ℕ) : Bool :=
  val (prog k) (encodeInput B) 27
    (Den.denOut (i * ((encodeInput B).length * (encodeInput B).length) +
      (u * (encodeInput B).length + v)) p b)
theorem inV : Round.InputsV (prog k) (encodeInput B) 28 k BIR MOR NOR n m (bibF k B) where
  bi := fun ctx R σ ei eu ev ep eb hi hu hv hp hb => by
    refine ⟨rok_ext (get27 k) (by norm_num) ?_, ?_⟩
    · rw [Den.denOutE_eval, eIdx_ev]
      exact Den.den_out_inr _ 27 Den.cubeE hDen (Round.wE k) (Round.lE k) wP rlR sgR mgR dnR _ _ _ _
        (fun σ => cube_eval _ σ) (fun σ => hDen_eval _ σ) (fun σ => wE_ev k _ σ)
        (fun σ => lE_ev k _ σ) _ _ _ (slot_lt hi hu hv) hp hb
    · simp only [BIR, refV_ext]
      rw [Den.denOutE_eval, eIdx_ev]
      rfl
  mo := fun ctx R σ ej hj => by
    refine ⟨rok_ext (g26 k) (by norm_num) (by rw [PA.dimsN_mOneO]; simp; omega), ?_⟩
    simp only [MOR, refV_ext, List.map_cons, List.map_nil]
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact PA.val_mOne (placed k) B _ (by omega)
  no := fun ctx R σ ej hj => by
    refine ⟨rok_ext (g5 k) (by norm_num) (by rw [PA.dimsN_nOne]; simp; omega), ?_⟩
    simp only [NOR, refV_ext, List.map_cons, List.map_nil]
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact PA.val_nOne (placed k) B _ (by omega)
theorem round_ok (hk : 0 < k) (u v : ℕ) (hu : u < n) (hv : v < n) :
    (csv (fun p b => val (prog k) (encodeInput B) 28
        (Round.roundOut k (encodeInput B).length u v p b)) (Z.Wfun k (encodeInput B).length) : ℤ) ≡
      Z.zmat B (Z.stAt k B (roundSchedule k (encodeInput B).length)).1 ⟨u, hu⟩ ⟨v, hv⟩
      [ZMOD 2 ^ Z.Wfun k (encodeInput B).length] :=
  Round.round_val k hk (prog k) (encodeInput B) 28 BIR MOR NOR (get28 k) B rfl (bibF k B) (inV k B)
    (fun i u v hi hu hv => den_ok k B i u v hi hu hv) u v hu hv
end
theorem three_sq_lt_pow (W : ℕ) (hW : 10 ≤ W) : 3 * W ^ 2 < 2 ^ W := by
  induction W, hW using Nat.le_induction with
  | base => norm_num
  | succ W hW ih =>
    have h2 : 2 ^ (W + 1) = 2 * 2 ^ W := by ring
    rw [h2]
    nlinarith
theorem lout_lt (k N : ℕ) : Out.LoutN N (Z.Wfun k N) < 2 ^ Z.Wfun k N := by
  set W := Z.Wfun k N
  have h1 : (N + 2) ^ 2 ≤ W := Wfun_ge k N
  have h2 : N + 2 ≤ W := le_trans (by nlinarith) h1
  have h3 : N * N ≤ W := le_trans (by nlinarith) h1
  have h4 : 2 ^ 8 ≤ W := by
    have : 2 ^ (8 * k + 8) ≥ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h5 : 1 ≤ (N + 2) ^ 2 := by nlinarith
    show 2 ^ 8 ≤ 2 ^ (8 * k + 8) * (N + 2) ^ 2
    nlinarith
  have := three_sq_lt_pow W (by omega)
  unfold Out.LoutN
  have : N * N * (2 * W + 7) ≤ W * (2 * W + 7) := Nat.mul_le_mul_right _ h3
  nlinarith
theorem outDecl_dimsN (k N : ℕ) :
    (Out.outDecl 30 (Round.wE k) (hOut k)).dimsN N = [Out.LoutN N (Z.Wfun k N)] := by
  rw [Out.outDecl, compile_dimsN]
  simp only [fdims, List.map_cons, List.map_nil, Out.LoutE, Out.OE, E.eval, wE_ev, Out.LoutN]
  congr 1
  have : N + 1 + N * N * (2 * Z.Wfun k N + 7) = N + 1 + N * N * (2 * Z.Wfun k N + 7) := rfl
  omega
end Top
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace Top
open Blk CS
section
variable (k : ℕ) {n m : ℕ} (B : Fin m → QMatrix n)
noncomputable def zF (u v : ℕ) : ℤ :=
  if h : u < n ∧ v < n then
    Z.zmat B (Z.stAt k B (roundSchedule k (encodeInput B).length)).1 ⟨u, h.1⟩ ⟨v, h.2⟩ else 0
theorem zF_matrix :
    (fun u v : Fin n => ((zF k B u v : ℤ) : ℚ)) = Z.outZ k B (roundSchedule k (encodeInput B).length) := by
  funext u v
  simp [zF, Z.outZ, u.2, v.2]
theorem out_ok (hk : 0 < k) :
    (encodeMatrix (Z.outZ k B (roundSchedule k (encodeInput B).length))).length ≤
      Out.LoutN (encodeInput B).length (Z.Wfun k (encodeInput B).length) ∧
    ∀ j < Out.LoutN (encodeInput B).length (Z.Wfun k (encodeInput B).length),
      val (prog k) (encodeInput B) 31 [j] =
        (encodeMatrix (Z.outZ k B (roundSchedule k (encodeInput B).length))).getD j false := by
  rw [← zF_matrix]
  have hW3 : 3 ≤ Z.Wfun k (encodeInput B).length := by
    have := Wfun_ge k (encodeInput B).length
    have h4 : 4 ≤ ((encodeInput B).length + 2) ^ 2 := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_left (by omega) 2
    omega
  have hbd := (Z.bounds_proof k hk B).2
  exact Out.out_val (prog k) (encodeInput B) 30 (Round.wE k) (Round.lE k) (hOut k) nOneR YR
    (Z.Wfun k (encodeInput B).length) (Nat.clog 2 (Z.Wfun k (encodeInput B).length))
    (Nat.clog 2 ((encodeInput B).length * (encodeInput B).length *
      (2 * Z.Wfun k (encodeInput B).length + 7) + ((encodeInput B).length + 2))) n
    (fun σ => wE_ev k _ σ) (fun σ => lE_ev k _ σ) (fun σ => hOut_ev k _ σ) hW3
    (Nat.le_pow_clog (by norm_num) _)
    (by have := Nat.le_pow_clog (b := 2) (by norm_num)
          ((encodeInput B).length * (encodeInput B).length *
            (2 * Z.Wfun k (encodeInput B).length + 7) + ((encodeInput B).length + 2))
        omega)
    (lout_lt k _) (get30 k) (get31 k) (hn_le B)
    (fun ctx R σ e he => ⟨rok_ext (g5 k) (by norm_num) (by rw [PA.dimsN_nOne]; simp; omega), by
      simp only [nOneR, refV_ext, List.map_cons, List.map_nil]
      rw [Bool.eq_iff_iff, decide_eq_true_iff]
      exact PA.val_nOne (placed k) B _ (by omega)⟩)
    (fun u v p b => val (prog k) (encodeInput B) 28 (Round.roundOut k (encodeInput B).length u v p b))
    (zF k B)
    (fun ctx R σ eu ev ep eb hu hv hp hb => ⟨rok_ext (get29 k) (by norm_num)
        (by rw [yDecl_dimsN]; simp [hu, hv, hp, hb]), by
      simp only [YR, refV_ext, List.map_cons, List.map_nil]
      exact y_val k _ _ _ _ _ hu hv hp hb⟩)
    (fun u v hu hv => ⟨by simpa [zF, hu, hv] using round_ok k B hk u v hu hv,
      by simpa [zF, hu, hv] using hbd ⟨u, hu⟩ ⟨v, hv⟩⟩)
theorem outSize_prog (N : ℕ) : outSize (prog k) N = Out.LoutN N (Z.Wfun k N) := by
  simp only [outSize]
  rw [show (prog k).out = 31 from rfl, get31 k]
  simp [Decl.sizeN, outDecl_dimsN]
theorem prog_eval (hk : 0 < k) :
    booleanEval (circuitOf (prog k) (encodeInput B).length) (encodeInput B) =
      encodeMatrix (Z.outZ k B (roundSchedule k (encodeInput B).length)) ++
        List.replicate (Out.LoutN (encodeInput B).length (Z.Wfun k (encodeInput B).length) -
          (encodeMatrix (Z.outZ k B (roundSchedule k (encodeInput B).length))).length) false := by
  obtain ⟨hlen, hval⟩ := out_ok k B hk
  rw [booleanEval_circuitOf, outSize_prog]
  set L := Out.LoutN (encodeInput B).length (Z.Wfun k (encodeInput B).length)
  set enc := encodeMatrix (Z.outZ k B (roundSchedule k (encodeInput B).length))
  apply List.ext_getElem
  · simp; omega
  · intro j h1 h2
    simp only [List.length_map, List.length_range] at h1
    rw [List.getElem_map, List.getElem_range]
    have hw := wires_arr (prog k) (encodeInput B) 31 [j] (by rw [decls_len]; norm_num)
      (by rw [PA.declAt_of (get31 k), outDecl_dimsN]; simpa using h1)
    rw [PA.declAt_of (get31 k), outDecl_dimsN] at hw
    simp only [lin, List.headD_cons, List.prod_nil, mul_one, add_zero] at hw
    rw [show (prog k).out = 31 from rfl, hw, hval j h1]
    rw [List.getElem_append]
    split_ifs with hj
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : enc.length ≤ j)]
end
end Top
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace Top
open Blk CS
section
variable (k N : ℕ)
def dDen : ℕ := PA.OUTd (PA.hgt N) + (Nat.clog 2 (N * (N * N)) + 1 + 4) *
  (12 * Nat.clog 2 (Z.Wfun k N) + 14)
theorem den_dep_ok (e p b : ℕ) (he : e < N * (N * N)) (hp : p < 2) (hb : b < Z.Wfun k N) :
    dep (prog k) N 27 (Den.denOut e p b) ≤ dDen k N := by
  have hW1 : N + 1 ≤ Z.Wfun k N := by have := Wfun_ge k N; nlinarith
  have := Den.den_dep (prog k) N 27 Den.cubeE hDen (Round.wE k) (Round.lE k) wP rlR sgR mgR dnR
    (N * (N * N)) (Nat.clog 2 (N * (N * N)) + 1) (Z.Wfun k N) (Nat.clog 2 (Z.Wfun k N)) (N + 1)
    (get27 k) (fun σ => cube_eval N σ) (fun σ => hDen_eval N σ) (fun σ => wE_ev k N σ)
    (fun σ => lE_ev k N σ) (fun σ => wP_eval N σ) (by omega)
    (le_trans (Nat.le_pow_clog (by norm_num) _) (Nat.pow_le_pow_right (by norm_num) (by omega)))
    (Nat.le_pow_clog (by norm_num) _) hW1 (by omega) (PA.OUTd (PA.hgt N))
    (fun ctx R σ ee _ => ⟨rok_ext (g0 k) (by norm_num) (by simp [PA.dimsN_TRUE, E.eval]), by
      simp only [rlR, refD_ext]
      exact le_trans (PA.dep_TRUE (placed k) N _ (by simp [PA.dimsN_TRUE, E.eval])) (Nat.zero_le _)⟩)
    (fun ctx R σ ee he => ⟨rok_ext (g23 k) (by norm_num) (by rw [PA.dimsN_sgn]; exact fa3 he), by
      simp only [sgR, refD_ext]
      exact PA.dep_sgn (placed k) N _ (by rw [PA.dimsN_sgn]; exact fa3 he)⟩)
    (fun ctx R σ ee bb he hb => ⟨rok_ext (g24 k) (by norm_num) (by rw [PA.dimsN_mag]; exact fa4 he hb), by
      simp only [mgR, refD_ext]
      exact PA.dep_mag (placed k) N _ (by rw [PA.dimsN_mag]; exact fa4 he hb)⟩)
    (fun ctx R σ ee bb he hb => ⟨rok_ext (g25 k) (by norm_num) (by rw [PA.dimsN_den]; exact fa4 he hb), by
      simp only [dnR, refD_ext]
      exact PA.dep_den (placed k) N _ (by rw [PA.dimsN_den]; exact fa4 he hb)⟩)
    e p b he hp hb
  unfold dDen; omega
theorem OUTd_le_dDen : PA.OUTd (PA.hgt N) ≤ dDen k N := by unfold dDen; omega
theorem inD : Round.InputsD (prog k) N 28 k BIR MOR NOR (dDen k N) where
  bi := fun ctx R σ ei eu ev ep eb hi hu hv hp hb => by
    have hfa : List.Forall₂ (· < ·) ((Den.denOutE (eIdxE ei eu ev) ep eb).map (E.eval N σ))
        (((denBlk k).compile 27).dimsN N) := by
      rw [Den.denOutE_eval, eIdx_ev]
      exact Den.den_out_inr _ 27 Den.cubeE hDen (Round.wE k) (Round.lE k) wP rlR sgR mgR dnR _ _ _ _
        (fun σ => cube_eval _ σ) (fun σ => hDen_eval _ σ) (fun σ => wE_ev k _ σ)
        (fun σ => lE_ev k _ σ) _ _ _ (slot_lt hi hu hv) hp hb
    refine ⟨rok_ext (get27 k) (by norm_num) hfa, ?_⟩
    simp only [BIR, refD_ext]
    rw [Den.denOutE_eval, eIdx_ev]
    exact den_dep_ok k N _ _ _ (slot_lt hi hu hv) hp hb
  mo := fun ctx R σ ej hj => by
    have hfa : List.Forall₂ (· < ·) ([ej].map (E.eval N σ)) ((PA.dmOneO 0).dimsN N) := by
      rw [PA.dimsN_mOneO]; simp; omega
    refine ⟨rok_ext (g26 k) (by norm_num) hfa, ?_⟩
    simp only [MOR, refD_ext]
    exact le_trans (PA.dep_mOneO (placed k) N _ hfa) (OUTd_le_dDen k N)
  no := fun ctx R σ ej hj => by
    have hfa : List.Forall₂ (· < ·) ([ej].map (E.eval N σ)) ((PA.dnOne 0).dimsN N) := by
      rw [PA.dimsN_nOne]; simp; omega
    refine ⟨rok_ext (g5 k) (by norm_num) hfa, ?_⟩
    simp only [NOR, refD_ext]
    exact le_trans (PA.dep_nOneO (placed k) N _ hfa) (OUTd_le_dDen k N)
theorem y_dep (CR : ℕ) (hCR : ∀ u v p b, u < N → v < N → p < 2 → b < Z.Wfun k N →
      dep (prog k) N 28 (Round.roundOut k N u v p b) ≤ dDen k N + CR * logBound N ^ 3)
    (u v p b : ℕ) (hu : u < N) (hv : v < N) (hp : p < 2) (hb : b < Z.Wfun k N) :
    dep (prog k) N 29 [u, v, p, b] ≤ dDen k N + CR * logBound N ^ 3 + 1 := by
  have hidx : List.Forall₂ (· < ·) [u, v, p, b] ((declAt (prog k) 29).dimsN N) := by
    rw [PA.declAt_of (get29 k), yDecl_dimsN]; simp [hu, hv, hp, hb]
  refine le_trans (dep_unfold_le (prog k) N 29 _ (by rw [decls_len]; norm_num)
    ((indices_mem_iff _ _).2 hidx)) ?_
  have hd : (declAt (prog k) 29).body = .or (yRef k) (yRef k) := by
    rw [PA.declAt_of (get29 k)]; rfl
  rw [hd]
  have hr : refDep (prog k) N 29 (lin ((declAt (prog k) 29).dimsN N) [u, v, p, b]) [u, v, p, b]
      (yRef k) ≤ dDen k N + CR * logBound N ^ 3 := by
    unfold yRef
    refine PA.refDep_arr_le2 (get28 k) _ fun _ => ?_
    rw [Round.roundOutE_eval]
    exact hCR u v p b hu hv hp hb
  exact PA.bodyDep_or_le hr hr
end
theorem two_pow_logBound (N : ℕ) : N + 2 ≤ 2 ^ logBound N := by
  unfold logBound
  rw [Nat.log2_eq_log_two]
  exact (Nat.lt_pow_succ_log_self (by norm_num) _).le
theorem clog_le_of (N a b x : ℕ) (hx : x ≤ 2 ^ a * (N + 2) ^ b) :
    Nat.clog 2 x ≤ a + b * logBound N := by
  apply Nat.clog_le_of_le_pow
  calc x ≤ 2 ^ a * (N + 2) ^ b := hx
    _ ≤ 2 ^ a * (2 ^ logBound N) ^ b := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (two_pow_logBound N) _)
    _ = 2 ^ (a + b * logBound N) := by rw [← pow_mul, ← pow_add, Nat.mul_comm (logBound N)]
theorem clog_h (N : ℕ) : Nat.clog 2 (N * (N * N)) ≤ 0 + 3 * logBound N :=
  clog_le_of N 0 3 _ (by
    have : N * (N * N) ≤ (N + 2) ^ 3 := by
      calc N * (N * N) ≤ (N + 2) * ((N + 2) * (N + 2)) := by
            apply Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
        _ = (N + 2) ^ 3 := by ring
    simpa using this)
theorem clog_L (k N : ℕ) : Nat.clog 2 (Z.Wfun k N) ≤ (8 * k + 8) + 2 * logBound N :=
  clog_le_of N _ _ _ le_rfl
theorem clog_H (k N : ℕ) :
    Nat.clog 2 (N * N * (2 * Z.Wfun k N + 7) + (N + 2)) ≤ (8 * k + 11) + 4 * logBound N := by
  apply clog_le_of
  have hW := Wfun_ge k N
  have h1 : N * N ≤ (N + 2) ^ 2 := by nlinarith
  have h2 : 2 * Z.Wfun k N + 7 ≤ 4 * Z.Wfun k N := by nlinarith
  have h3 : N + 2 ≤ (N + 2) ^ 2 := by nlinarith
  have h4 : N * N * (2 * Z.Wfun k N + 7) ≤ (N + 2) ^ 2 * (4 * Z.Wfun k N) := Nat.mul_le_mul h1 h2
  have h5 : (N + 2) ^ 2 ≤ (N + 2) ^ 2 * Z.Wfun k N := Nat.le_mul_of_pos_right _ (by nlinarith)
  have e : 2 ^ (8 * k + 11) * (N + 2) ^ 4 = 8 * ((N + 2) ^ 2 * Z.Wfun k N) := by
    unfold Z.Wfun; ring
  rw [e]
  nlinarith
end Top
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace Top
open Blk CS
theorem depth_arith (K1 K2 CR ℓ O h0 L H : ℕ) (hl : 1 ≤ ℓ) (hO : O ≤ 20 * ℓ ^ 2) (hh : h0 ≤ 0 + 3 * ℓ)
    (hL : L ≤ K1 + 2 * ℓ) (hH : H ≤ K2 + 4 * ℓ) :
    O + (h0 + 1 + 4) * (12 * L + 14) + CR * ℓ ^ 3 + 1 + 7 * L + 14 * H + 30 + 1 ≤
      (20 + 8 * (12 * K1 + 38) + CR + (7 * K1 + 14 * K2 + 102)) * ℓ ^ 3 := by
  have a1 : h0 + 1 + 4 ≤ 8 * ℓ := by omega
  have a2 : 12 * L + 14 ≤ (12 * K1 + 38) * ℓ := by nlinarith
  have a3 : (h0 + 1 + 4) * (12 * L + 14) ≤ 8 * (12 * K1 + 38) * (ℓ * ℓ) := by
    calc (h0 + 1 + 4) * (12 * L + 14) ≤ (8 * ℓ) * ((12 * K1 + 38) * ℓ) := Nat.mul_le_mul a1 a2
      _ = 8 * (12 * K1 + 38) * (ℓ * ℓ) := by ring
  have l2 : ℓ * ℓ ≤ ℓ ^ 3 := by nlinarith
  have l1 : ℓ ≤ ℓ ^ 3 := by nlinarith
  have l2' : ℓ ^ 2 ≤ ℓ ^ 3 := by nlinarith
  have a4 : 7 * L + 14 * H + 32 ≤ (7 * K1 + 14 * K2 + 102) * ℓ := by nlinarith
  have b1 := Nat.mul_le_mul_left 20 l2'
  have b2 := Nat.mul_le_mul_left (8 * (12 * K1 + 38)) l2
  have b3 := Nat.mul_le_mul_left (7 * K1 + 14 * K2 + 102) l1
  have e : (20 + 8 * (12 * K1 + 38) + CR + (7 * K1 + 14 * K2 + 102)) * ℓ ^ 3 =
      20 * ℓ ^ 3 + 8 * (12 * K1 + 38) * ℓ ^ 3 + CR * ℓ ^ 3 + (7 * K1 + 14 * K2 + 102) * ℓ ^ 3 := by ring
  rw [e]
  nlinarith
theorem depth_main (k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, 0 < C ∧ ∀ N, circuitDepth (circuitOf (prog k) N) ≤ C * logBound N ^ 3 := by
  obtain ⟨CR, hCR⟩ := Round.round_dep k hk
  refine ⟨20 + 8 * (12 * (8 * k + 8) + 38) + CR + (7 * (8 * k + 8) + 14 * (8 * k + 11) + 102),
    by omega, fun N => ?_⟩
  have hR := hCR (prog k) N 28 BIR MOR NOR (get28 k) (dDen k N) (inD k N)
  have hW3 : 3 ≤ Z.Wfun k N := by
    have := Wfun_ge k N
    have h4 : 4 ≤ (N + 2) ^ 2 := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_left (by omega) 2
    omega
  have hO := Out.out_dep (prog k) N 30 (Round.wE k) (Round.lE k) (hOut k) nOneR YR
    (Z.Wfun k N) (Nat.clog 2 (Z.Wfun k N)) (Nat.clog 2 (N * N * (2 * Z.Wfun k N + 7) + (N + 2)))
    (fun σ => wE_ev k N σ) (fun σ => lE_ev k N σ) (fun σ => hOut_ev k N σ) hW3
    (Nat.le_pow_clog (by norm_num) _)
    (by have := Nat.le_pow_clog (b := 2) (by norm_num) (N * N * (2 * Z.Wfun k N + 7) + (N + 2))
        omega)
    (get30 k) (get31 k) (dDen k N + CR * logBound N ^ 3 + 1)
    (fun ctx R σ e he => by
      have hfa : List.Forall₂ (· < ·) ([e].map (E.eval N σ)) ((PA.dnOne 0).dimsN N) := by
        rw [PA.dimsN_nOne]; simp; omega
      refine ⟨rok_ext (g5 k) (by norm_num) hfa, ?_⟩
      simp only [nOneR, refD_ext]
      have := le_trans (PA.dep_nOneO (placed k) N _ hfa) (OUTd_le_dDen k N)
      simp only [PA.nOneA, Nat.zero_add] at this
      omega)
    (fun ctx R σ eu ev ep eb hu hv hp hb => by
      refine ⟨rok_ext (get29 k) (by norm_num) (by rw [yDecl_dimsN]; simp [hu, hv, hp, hb]), ?_⟩
      simp only [YR, refD_ext, List.map_cons, List.map_nil]
      exact y_dep k N CR hR _ _ _ _ hu hv hp hb)
  refine le_trans (circuitDepth_circuitOf_le (prog k) N
    (dDen k N + CR * logBound N ^ 3 + 1 + 7 * Nat.clog 2 (Z.Wfun k N) +
      14 * Nat.clog 2 (N * N * (2 * Z.Wfun k N + 7) + (N + 2)) + 30) fun j hj => ?_) ?_
  · rw [outSize_prog] at hj
    have hw := depths_arr (prog k) N 31 [j] (by rw [decls_len]; norm_num)
      (by rw [PA.declAt_of (get31 k), outDecl_dimsN]; simpa using hj)
    rw [PA.declAt_of (get31 k), outDecl_dimsN] at hw
    simp only [lin, List.headD_cons, List.prod_nil, mul_one, add_zero] at hw
    rw [show (prog k).out = 31 from rfl, hw]
    exact hO j hj
  · have hl : 1 ≤ logBound N := by unfold logBound; omega
    have hOd : PA.OUTd (PA.hgt N) ≤ 20 * logBound N ^ 2 := PA.OUTd_le N
    have := depth_arith (8 * k + 8) (8 * k + 11) CR (logBound N) (PA.OUTd (PA.hgt N))
      (Nat.clog 2 (N * (N * N))) (Nat.clog 2 (Z.Wfun k N))
      (Nat.clog 2 (N * N * (2 * Z.Wfun k N + 7) + (N + 2))) hl hOd (clog_h N) (clog_L k N) (clog_H k N)
    unfold dDen
    omega
end Top
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace Top
open Blk CS
section
variable (k N : ℕ) (σ : List ℕ)
theorem W_facts : (N + 2) ^ 2 ≤ Z.Wfun k N ∧ 2 ^ (8 * k + 8) ≤ Z.Wfun k N ∧ N + 2 ≤ Z.Wfun k N ∧
    256 ≤ Z.Wfun k N := by
  have h1 := Wfun_ge k N
  have h2 : 2 ^ (8 * k + 8) ≤ Z.Wfun k N := by
    unfold Z.Wfun; exact Nat.le_mul_of_pos_right _ (by positivity)
  have h3 : 2 ^ 8 ≤ 2 ^ (8 * k + 8) := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine ⟨h1, h2, le_trans (by nlinarith) h1, le_trans (by norm_num) (le_trans h3 h2)⟩
theorem wE_maxv : (Round.wE k).maxv N σ ≤ Z.Wfun k N := by
  obtain ⟨h1, h2, h3, -⟩ := W_facts k N
  have e : Z.Wfun k N = 2 ^ (8 * k + 8) * ((N + 2) * (N + 2)) := by unfold Z.Wfun; ring
  have hP : (N + 2) * (N + 2) ≤ Z.Wfun k N := by nlinarith
  simp only [Round.wE, E.maxv, E.eval]
  rw [← e]
  simp only [max_le_iff]
  omega
theorem lE_maxv : (Round.lE k).maxv N σ ≤ 2 * Z.Wfun k N + 2 := by
  unfold Round.lE
  apply CE.maxv_clogE N σ
  · exact le_trans (wE_maxv k N σ) (by omega)
  · rw [wE_ev]
theorem cube_maxv : Den.cubeE.maxv N σ ≤ N * (N * N) := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h; simp [Den.cubeE, E.maxv, E.eval]
  · have a : N ≤ N * N := Nat.le_mul_of_pos_left _ h
    have b : N * N ≤ N * (N * N) := Nat.le_mul_of_pos_left _ h
    simp only [Den.cubeE, E.maxv, E.eval, max_le_iff]
    omega
theorem hDen_maxv : hDen.maxv N σ ≤ 2 * (N * (N * N)) + 3 := by
  have hc : (CE.clogE Den.cubeE).maxv N σ ≤ 2 * (N * (N * N)) + 2 :=
    CE.maxv_clogE N σ _ _ (le_trans (cube_maxv N σ) (by omega)) (by rw [cube_eval])
  have he : Nat.clog 2 (N * (N * N)) ≤ N * (N * N) :=
    Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  simp only [hDen, E.maxv, E.eval, CE.eval_clogE, cube_eval, max_le_iff]
  omega
theorem wP_maxv : wP.maxv N σ ≤ N + 1 := by
  simp only [wP, E.maxv, E.eval, max_le_iff]; omega
def Xo : ℕ := N * N * (2 * Z.Wfun k N + 7) + (N + 2)
theorem hOut_maxv : (hOut k).maxv N σ ≤ 2 * Xo k N + 2 * Z.Wfun k N + 9 := by
  unfold hOut
  have hw := wE_maxv k N σ
  apply CE.maxv_clogE N σ
  · simp only [Out.OE, E.maxv, E.eval, wE_ev, max_le_iff]
    unfold Xo
    have a1 : N * N ≤ N * N * (2 * Z.Wfun k N + 7) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  · simp only [Out.OE, E.eval, wE_ev]; unfold Xo; omega
theorem hNE_maxv : Round.hNE.maxv N σ ≤ 2 * (N + 1) + 2 := by
  unfold Round.hNE
  apply CE.maxv_clogE N σ
  · simp only [E.maxv, E.eval, max_le_iff]; omega
  · simp [E.eval]
end
def B0 (k cR N : ℕ) : ℕ := 2 ^ (8 * k + 20) * (N + 2) ^ (cR + 8)
theorem B0_ge (k cR N : ℕ) : 4096 * (Z.Wfun k N * (N + 2) ^ 2) ≤ B0 k cR N ∧
    (N + 2) ^ cR ≤ B0 k cR N ∧ (N + 2) ^ 8 ≤ B0 k cR N := by
  have h1 : (N + 2) ^ (cR + 8) = (N + 2) ^ cR * (N + 2) ^ 8 := pow_add _ _ _
  have h4 : (N + 2) ^ 4 ≤ (N + 2) ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
  have e : 4096 * (Z.Wfun k N * (N + 2) ^ 2) = 2 ^ (8 * k + 20) * (N + 2) ^ 4 := by
    unfold Z.Wfun; ring
  have h2 : 1 ≤ (N + 2) ^ cR := Nat.one_le_pow _ _ (by omega)
  have h3 : 1 ≤ 2 ^ (8 * k + 20) := Nat.one_le_two_pow
  have hr : 1 ≤ (N + 2) ^ 8 := Nat.one_le_pow _ _ (by omega)
  rw [e, B0, h1]
  generalize 2 ^ (8 * k + 20) = a at *
  generalize (N + 2) ^ cR = q at *
  generalize (N + 2) ^ 8 = r at *
  generalize (N + 2) ^ 4 = t at *
  refine ⟨Nat.mul_le_mul_left _ (le_trans h4 (Nat.le_mul_of_pos_left _ h2)), ?_, ?_⟩
  · exact le_trans (Nat.le_mul_of_pos_right _ hr) (Nat.le_mul_of_pos_left _ h3)
  · exact le_trans (Nat.le_mul_of_pos_left _ h2) (Nat.le_mul_of_pos_left _ h3)
theorem B0_facts (k cR N : ℕ) :
    10 < (B0 k cR N) ∧ N * (N * N) + 1 < (B0 k cR N) ∧ N * N < (B0 k cR N) ∧ N + 2 < (B0 k cR N) ∧ 2 * (Z.Wfun k N) + 8 < (B0 k cR N) ∧
    2 * (N * (N * N)) + 3 < (B0 k cR N) ∧ 2 * (Z.Wfun k N) + 4 < (B0 k cR N) ∧
    2 ^ (Nat.clog 2 (N * (N * N)) + 1) < (B0 k cR N) ∧ 2 ^ (Nat.clog 2 (Z.Wfun k N) + 1) < (B0 k cR N) ∧ 2 * 2 ^ Nat.clog 2 (Z.Wfun k N) + 3 < (B0 k cR N) ∧
    2 ^ Nat.clog 2 (Xo k N) < (B0 k cR N) ∧ 2 * Xo k N + 2 * (Z.Wfun k N) + 9 < (B0 k cR N) ∧ 4 * (Z.Wfun k N) + 20 < (B0 k cR N) ∧
    (3 * (N + 2) + (N + 1)) ^ 6 < (B0 k cR N) * (B0 k cR N) := by
  obtain ⟨hW1, -, hW3, hW4⟩ := W_facts k N
  obtain ⟨hB1, -, hB3⟩ := B0_ge k cR N
  have hp2 : 4 ≤ (N + 2) ^ 2 := by nlinarith
  have hV : (Z.Wfun k N) * 4 ≤ (Z.Wfun k N) * (N + 2) ^ 2 := Nat.mul_le_mul_left _ hp2
  have hNN : N * N ≤ (N + 2) ^ 2 := by nlinarith
  have hN3' : N * (N * N) ≤ (N + 2) ^ 2 * (N + 2) ^ 2 := by nlinarith
  have hN3 : N * (N * N) ≤ (Z.Wfun k N) * (N + 2) ^ 2 :=
    le_trans hN3' (by rw [Nat.mul_comm (Z.Wfun k N)]; exact Nat.mul_le_mul_left _ hW1)
  have hX : Xo k N ≤ 4 * ((Z.Wfun k N) * (N + 2) ^ 2) := by
    unfold Xo
    have b : N * N * (2 * (Z.Wfun k N) + 7) ≤ (N + 2) ^ 2 * (3 * (Z.Wfun k N)) := Nat.mul_le_mul hNN (by omega)
    have c : (N + 2) ^ 2 * (3 * (Z.Wfun k N)) = 3 * ((Z.Wfun k N) * (N + 2) ^ 2) := by ring
    omega
  have hc1 := CE.two_pow_clog_le (N * (N * N))
  have hc2 := CE.two_pow_clog_le (Z.Wfun k N)
  have hc3 := CE.two_pow_clog_le (Xo k N)
  have e1 : 2 ^ (Nat.clog 2 (N * (N * N)) + 1) = 2 * 2 ^ Nat.clog 2 (N * (N * N)) := by ring
  have e2 : 2 ^ (Nat.clog 2 (Z.Wfun k N) + 1) = 2 * 2 ^ Nat.clog 2 (Z.Wfun k N) := by ring
  have h6 : (3 * (N + 2) + (N + 1)) ^ 6 ≤ (4 * (N + 2)) ^ 6 := Nat.pow_le_pow_left (by omega) 6
  have h7 : (4 * (N + 2)) ^ 6 = 4096 * (N + 2) ^ 6 := by ring
  have h8 : (N + 2) ^ 6 ≤ (N + 2) ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
  have h9 : (N + 2) ^ 8 * 4097 ≤ (B0 k cR N) * (B0 k cR N) := Nat.mul_le_mul hB3 (by omega)
  have h10 : 1 ≤ (N + 2) ^ 8 := Nat.one_le_pow _ _ (by omega)
  rw [e1, e2]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega⟩
end Top
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace Top
open Blk CS
def OutBoundedFix : Prop :=
  ∀ (N B self : ℕ) (WE LE HE : E) (nOne : E → BRef) (Y : E → E → E → E → BRef) (W L H : ℕ),
    (∀ σ, WE.eval N σ = W) → (∀ σ, LE.eval N σ = L) → (∀ σ, HE.eval N σ = H) →
    N * N * (2 * W + 7) + N + 1 < 2 ^ H →
    10 < B → 2 ^ H < B → 2 * 2 ^ L + 3 < B → 2 * W + 8 < B →
    (∀ σ, WE.maxv N σ < B) → (∀ σ, LE.maxv N σ < B) → (∀ σ, HE.maxv N σ < B) →
    (∀ σ (e : E) (M : ℕ), e.maxv N σ < M → ∀ f ∈ BRef.exprs (nOne e), f.maxv N σ < M) →
    (∀ σ (eu ev ep eb : E) (M : ℕ), eu.maxv N σ < M → ev.maxv N σ < M →
      ep.maxv N σ < M → eb.maxv N σ < M → ∀ f ∈ BRef.exprs (Y eu ev ep eb), f.maxv N σ < M) →
    (∀ e, BRef.cmax (nOne e) ≤ 8) → (∀ eu ev ep eb, BRef.cmax (Y eu ev ep eb) ≤ 8) →
    (∀ e ∈ ((Out.outRoot WE LE HE nOne Y).compile self).dims, e.maxv N [] < B) ∧
    (∀ σ : List ℕ, (∀ i ∈ σ, i < B) →
      ∀ e ∈ ((Out.outRoot WE LE HE nOne Y).compile self).body.exprs, e.maxv N σ < 2 * B * B + 2) ∧
    (∀ e ∈ (Out.outDecl self WE HE).dims, e.maxv N [] < B) ∧
    (∀ σ : List ℕ, (∀ i ∈ σ, i < B) →
      ∀ e ∈ (Out.outDecl self WE HE).body.exprs, e.maxv N σ < 2 * B * B + 2)
theorem forall₂_bound {idx ds : List ℕ} (h : List.Forall₂ (· < ·) idx ds) {M : ℕ}
    (hd : ∀ v ∈ ds, v < M) : ∀ i ∈ idx, i < M := by
  induction h with
  | nil => simp
  | cons hab _ ih =>
    intro i hi
    rcases List.mem_cons.1 hi with rfl | hi
    · exact lt_trans hab (hd _ (by simp))
    · exact ih (fun v hv => hd v (by simp [hv])) i hi
theorem idx_bound {ds idx : List ℕ} (h : idx ∈ indices ds) {M : ℕ} (hd : ∀ v ∈ ds, v < M) :
    ∀ i ∈ idx, i < M := forall₂_bound ((indices_mem_iff _ _).1 h) hd
theorem dimsN_bound {d : Decl} {N M : ℕ} (h : ∀ e ∈ d.dims, e.maxv N [] < M) :
    ∀ v ∈ d.dimsN N, v < M := by
  intro v hv
  simp only [Decl.dimsN, List.mem_map] at hv
  obtain ⟨e, he, rfl⟩ := hv
  exact lt_of_le_of_lt (CE.eval_le_maxv N e []) (h e he)
theorem drop_prod_bound {d : Decl} {N M : ℕ} (hM : 1 ≤ M) (h : ∀ e ∈ d.dims, e.maxv N [] < M)
    (hl : d.dims.length ≤ 16) (k : ℕ) : ((d.dimsN N).drop k).prod ≤ M ^ 16 := by
  have hb := dimsN_bound h
  calc ((d.dimsN N).drop k).prod ≤ M ^ ((d.dimsN N).drop k).length :=
        List.prod_le_pow_card _ _ fun x hx => (hb x (List.mem_of_mem_drop hx)).le
    _ ≤ M ^ 16 := Nat.pow_le_pow_right hM (by simp [Decl.dimsN]; omega)
theorem sizeN_bound {d : Decl} {N M : ℕ} (hM : 1 ≤ M) (h : ∀ e ∈ d.dims, e.maxv N [] < M)
    (hl : d.dims.length ≤ 16) : d.sizeN N ≤ M ^ 16 := by
  have := drop_prod_bound hM h hl 0
  simpa [Decl.sizeN] using this
structure DeclOK (d : Decl) (N M : ℕ) : Prop where
  dims : ∀ e ∈ d.dims, e.maxv N [] < M
  len : d.dims.length ≤ 16
  body : ∀ idx ∈ indices (d.dimsN N), ∀ e ∈ d.body.exprs, e.maxv N idx < M
theorem hZ_maxv (k N : ℕ) (σ : List ℕ) : (Round.hZ k).maxv N σ ≤ 4 * Z.Wfun k N + 20 := by
  have h1 := hNE_maxv N σ
  have h2 := lE_maxv k N σ
  have e1 : Nat.clog 2 (N + 1) ≤ N + 1 := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have e2 : Nat.clog 2 (Z.Wfun k N) ≤ Z.Wfun k N := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  obtain ⟨-, -, hW3, -⟩ := W_facts k N
  simp only [Round.hZ, dotH, Round.hNE, E.maxv, E.eval, CE.eval_clogE, lE_ev, max_le_iff] at *
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
theorem getD_lt {σ : List ℕ} {B : ℕ} (hσ : ∀ i ∈ σ, i < B) (hB : 0 < B) (j : ℕ) : σ.getD j 0 < B := by
  rw [List.getD_eq_getElem?_getD]
  cases h : σ[j]? with
  | none => simpa using hB
  | some a => simpa using hσ a (List.mem_of_getElem? h)
section
variable (k cR N : ℕ)
theorem den_declOK : DeclOK ((denBlk k).compile 27) N (2 * B0 k cR N * B0 k cR N + 2) := by
  obtain ⟨hB10, hB1, hB2, hB3, hB4, hB5, hB6, hB7, hB8, -, -, -, -, -⟩ := B0_facts k cR N
  have hwm := wE_maxv k N
  have hlm := lE_maxv k N
  have hcm := cube_maxv N
  have hdm := hDen_maxv N
  have hpm := wP_maxv N
  have eL : Nat.clog 2 (Z.Wfun k N) ≤ Z.Wfun k N := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hBB : B0 k cR N ≤ B0 k cR N * B0 k cR N := Nat.le_mul_of_pos_left _ (by omega)
  have e2 : 2 * B0 k cR N * B0 k cR N = 2 * (B0 k cR N * B0 k cR N) := by ring
  have hcr : ∀ ee bb : E, BRef.cmax (rlR ee) < B0 k cR N ∧ BRef.cmax (sgR ee) < B0 k cR N ∧
      BRef.cmax (mgR ee bb) < B0 k cR N ∧ BRef.cmax (dnR ee bb) < B0 k cR N := fun _ _ => by
    simp only [rlR, sgR, mgR, dnR, BRef.cmax]; omega
  have hdims := Den.den_dims_maxv N (B0 k cR N) 27 Den.cubeE hDen (Round.wE k) (Round.lE k) wP
    rlR sgR mgR dnR (N * (N * N)) (Nat.clog 2 (N * (N * N)) + 1) (Nat.clog 2 (Z.Wfun k N))
    (cube_eval N []) (hDen_eval N []) (lE_ev k N []) hB10 (by have := hcm []; omega) (by omega)
    (by have := hdm []; omega) (by have := hwm []; omega) (by have := hlm []; omega) (by omega)
    hB7 hB8 hcr
  refine ⟨fun e he => by have := hdims e he; omega,
    (show ((denBlk k).compile 27).dims.length = 10 from rfl).le.trans (by norm_num), ?_⟩
  intro idx hidx e he
  have hσ := idx_bound hidx (dimsN_bound hdims)
  have := Den.den_exprs_maxv N (B0 k cR N) idx 27 Den.cubeE hDen (Round.wE k) (Round.lE k) wP
    rlR sgR mgR dnR (Nat.clog 2 (N * (N * N)) + 1) (Nat.clog 2 (Z.Wfun k N)) hσ hB10
    (hDen_eval N idx) (lE_ev k N idx) (by have := hcm idx; omega) (by have := hdm idx; omega)
    (by have := hwm idx; omega) (by have := hlm idx; omega) (by omega) (by have := hpm idx; omega)
    hB7 hB8 hcr
    (fun ee _ f hf => by simp [rlR, BRef.exprs] at hf; subst hf; simp only [E.maxv]; omega)
    (fun ee hee f hf => by
      simp only [sgR, BRef.exprs, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> simp only [iOf, uOf, vOf, E.maxv, E.eval, max_lt_iff] <;> omega)
    (fun ee bb hee hbb f hf => by
      simp only [mgR, BRef.exprs, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> (try simp only [iOf, uOf, vOf, E.maxv, E.eval, max_lt_iff]) <;> omega)
    (fun ee bb hee hbb f hf => by
      simp only [dnR, BRef.exprs, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> (try simp only [iOf, uOf, vOf, E.maxv, E.eval, max_lt_iff]) <;> omega)
    e he
  omega
theorem y_declOK : DeclOK (yDecl k) N (2 * B0 k cR N * B0 k cR N + 2) := by
  obtain ⟨hB10, hB1, hB2, hB3, hB4, hB5, hB6, hB7, hB8, -, -, -, hB13, -⟩ := B0_facts k cR N
  have hwm := wE_maxv k N
  have hBB : B0 k cR N ≤ B0 k cR N * B0 k cR N := Nat.le_mul_of_pos_left _ (by omega)
  have e2 : 2 * B0 k cR N * B0 k cR N = 2 * (B0 k cR N * B0 k cR N) := by ring
  have hdims : ∀ e ∈ (yDecl k).dims, e.maxv N [] < B0 k cR N := by
    intro e he
    simp only [yDecl, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · simp [E.maxv]; omega
    · simp [E.maxv]; omega
    · simp [E.maxv]; omega
    · have := hwm []; omega
  refine ⟨fun e he => by have := hdims e he; omega, by simp [yDecl], ?_⟩
  intro idx hidx e he
  have hσ := idx_bound hidx (dimsN_bound hdims)
  have hg := fun j => getD_lt hσ (by omega) j
  have hz := hZ_maxv k N idx
  have he' : e ∈ Round.roundOutE k (.v 0) (.v 1) (.v 2) (.v 3) := by
    simp only [yDecl, yRef, Body.exprs, Ref.exprs, List.mem_append, or_self] at he; exact he
  clear he
  simp only [Round.roundOutE, padE, List.length_cons,
    List.length_nil, List.cons_append, List.nil_append, List.mem_append, List.mem_cons,
    List.mem_replicate] at he'
  rcases he' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨-, rfl⟩ <;>
    (try simp only [E.maxv, E.eval, max_lt_iff]) <;>
    first | omega | (have := hg 0; omega) | (have := hg 1; omega) | (have := hg 2; omega) |
      (have := hg 3; omega) | (have := hg 2; refine ⟨?_, ?_, ?_⟩ <;> omega)
end
end Top
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace Top
open Blk CS
theorem BIR_exprs (N : ℕ) (σ : List ℕ) (M : ℕ) (a b c d e : E) (hM : 1 ≤ M)
    (hargs : ∀ e' ∈ [a, b, c, d, e], e'.maxv N σ ≤ M) :
    ∀ e' ∈ BRef.exprs (BIR a b c d e), e'.maxv N σ ≤ M * (N + 2) ^ 4 := by
  intro e' he'
  have ha := hargs a (by simp)
  have hb := hargs b (by simp)
  have hc := hargs c (by simp)
  have hd := hargs d (by simp)
  have he := hargs e (by simp)
  have ea := le_trans (CE.eval_le_maxv N a σ) ha
  have eb := le_trans (CE.eval_le_maxv N b σ) hb
  have ec := le_trans (CE.eval_le_maxv N c σ) hc
  have ed := le_trans (CE.eval_le_maxv N d σ) hd
  have hP16 : 16 ≤ (N + 2) ^ 4 := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ (N + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
  have hPN : N * N + N + 1 ≤ (N + 2) ^ 4 := by
    have : N * N + N + 1 ≤ (N + 2) ^ 2 := by nlinarith
    exact le_trans this (Nat.pow_le_pow_right (by omega) (by omega))
  have m16 : M * 16 ≤ M * (N + 2) ^ 4 := Nat.mul_le_mul_left _ hP16
  have h1 : a.eval N σ * (N * N) ≤ M * (N * N) := Nat.mul_le_mul_right _ ea
  have h2 : b.eval N σ * N ≤ M * N := Nat.mul_le_mul_right _ eb
  have h3 : M * (N * N + N + 1) ≤ M * (N + 2) ^ 4 := Nat.mul_le_mul_left _ hPN
  have h3' : M * (N * N + N + 1) = M * (N * N) + M * N + M := by ring
  have h4 : N * N + N + 1 ≤ M * (N * N + N + 1) := Nat.le_mul_of_pos_left _ hM
  simp only [BIR, BRef.exprs, Den.denOutE, List.mem_cons, List.not_mem_nil, or_false] at he'
  rcases he' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (try simp only [eIdxE, E.maxv, E.eval, max_le_iff]) <;> omega
theorem final_arith (B a N : ℕ) (hB : B ≤ (N + 2) ^ a) (hB1 : N + 2 < B) :
    N + 32 * (2 * B * B + 2) ^ 16 + 2 < (N + 2) ^ (32 * a + 38) ∧
    2 * B * B + 2 < (N + 2) ^ (32 * a + 38) ∧
    (2 * B * B + 2) ^ 16 < (N + 2) ^ (32 * a + 38) := by
  set M := 2 * B * B + 2 with hMdef
  have hBB : B * B ≤ (N + 2) ^ a * (N + 2) ^ a := Nat.mul_le_mul hB hB
  have hp2 : 4 ≤ (N + 2) ^ 2 := by nlinarith
  have hM1 : M ≤ (N + 2) ^ (2 * a + 2) := by
    have e : (N + 2) ^ (2 * a + 2) = (N + 2) ^ 2 * ((N + 2) ^ a * (N + 2) ^ a) := by ring
    rw [e]
    have : 4 * (B * B) ≤ (N + 2) ^ 2 * ((N + 2) ^ a * (N + 2) ^ a) := Nat.mul_le_mul hp2 hBB
    have hB2 : 1 ≤ B * B := Nat.mul_pos (by omega) (by omega)
    have e2 : M = 2 * (B * B) + 2 := by rw [hMdef]; ring
    omega
  have hM16 : M ^ 16 ≤ (N + 2) ^ (32 * a + 32) := by
    calc M ^ 16 ≤ ((N + 2) ^ (2 * a + 2)) ^ 16 := Nat.pow_le_pow_left hM1 16
      _ = (N + 2) ^ (32 * a + 32) := by rw [← pow_mul]; ring_nf
  have e3 : (N + 2) ^ (32 * a + 38) = (N + 2) ^ 6 * (N + 2) ^ (32 * a + 32) := by
    rw [← pow_add]; ring_nf
  have h64 : 64 ≤ (N + 2) ^ 6 := by
    calc 64 = 2 ^ 6 := by norm_num
      _ ≤ (N + 2) ^ 6 := Nat.pow_le_pow_left (by omega) 6
  have hBf : 64 * M ^ 16 ≤ (N + 2) ^ (32 * a + 38) := by
    rw [e3]; exact Nat.mul_le_mul h64 hM16
  have hMM : M ≤ M ^ 16 := by
    calc M = M ^ 1 := (pow_one M).symm
      _ ≤ M ^ 16 := Nat.pow_le_pow_right (by omega) (by omega)
  have hM2 : N + 3 ≤ M := by
    have : B ≤ B * B := Nat.le_mul_of_pos_left _ (by omega)
    rw [hMdef]; nlinarith
  refine ⟨by omega, by omega, by omega⟩
theorem B0_le_pow (k cR N : ℕ) : B0 k cR N ≤ (N + 2) ^ (8 * k + 28 + cR) := by
  unfold B0
  calc 2 ^ (8 * k + 20) * (N + 2) ^ (cR + 8) ≤ (N + 2) ^ (8 * k + 20) * (N + 2) ^ (cR + 8) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
    _ = (N + 2) ^ (8 * k + 28 + cR) := by rw [← pow_add]; ring_nf
theorem bounded_main (k : ℕ) (hk : 0 < k) (hfix : OutBoundedFix) :
    ∃ c, ∀ N, BoundedBy (prog k) N ((N + 2) ^ c) := by
  obtain ⟨cR, hR⟩ := Round.round_bounded k hk BIR MOR NOR 4 (fun _ _ _ _ _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun N σ M a b c d e hM hargs => BIR_exprs N σ M a b c d e hM hargs)
    (fun N σ M a hM ha e' he' => by
      simp only [MOR, BRef.exprs, List.mem_cons, List.not_mem_nil, or_false] at he'
      subst he'
      exact le_trans ha (Nat.le_mul_of_pos_right _ (by positivity)))
    (fun N σ M a hM ha e' he' => by
      simp only [NOR, BRef.exprs, List.mem_cons, List.not_mem_nil, or_false] at he'
      subst he'
      exact le_trans ha (Nat.le_mul_of_pos_right _ (by positivity)))
  refine ⟨32 * (8 * k + 28 + cR) + 38, fun N => ?_⟩
  obtain ⟨hB10, hB1, hB2, hB3, hB4, hB5, hB6, hB7, hB8, hB9, hB11, hB12, hB13, hB14⟩ :=
    B0_facts k cR N
  obtain ⟨-, hBR, -⟩ := B0_ge k cR N
  set B := B0 k cR N with hBdef
  set M := 2 * B * B + 2 with hMdef
  have hBB : B ≤ B * B := Nat.le_mul_of_pos_left _ (by omega)
  have eM : M = 2 * (B * B) + 2 := by rw [hMdef]; ring
  have hBM : B < M := by omega
  have hM1 : 1 ≤ M := by omega
  have hwm := wE_maxv k N
  have hlm := lE_maxv k N
  have hom := hOut_maxv k N
  obtain ⟨hRd, -, hRe⟩ := hR N 28
  have hRP : (N + 2) ^ cR < M := by omega
  have rOK : DeclOK ((roundBlk k).compile 28) N M :=
    ⟨fun e he => lt_trans (hRd e he) hRP,
      (show ((roundBlk k).compile 28).dims.length = 16 from rfl).le,
      fun idx hidx e he => lt_trans (hRe idx hidx e he) hRP⟩
  have hXo := Nat.le_pow_clog (b := 2) (by norm_num) (Xo k N)
  obtain ⟨hO1, hO2, hO3, hO4⟩ := hfix N B 30 (Round.wE k) (Round.lE k) (hOut k) nOneR YR
    (Z.Wfun k N) (Nat.clog 2 (Z.Wfun k N)) (Nat.clog 2 (Xo k N))
    (fun σ => wE_ev k N σ) (fun σ => lE_ev k N σ) (fun σ => hOut_ev k N σ)
    (by have eX : Xo k N = N * N * (2 * Z.Wfun k N + 7) + (N + 2) := rfl; omega) hB10 hB11 hB9 hB4
    (fun σ => by have := hwm σ; omega) (fun σ => by have := hlm σ; omega)
    (fun σ => by have := hom σ; omega)
    (fun σ e M' h f hf => by
      simp only [nOneR, BRef.exprs, List.mem_cons, List.not_mem_nil, or_false] at hf
      subst hf; exact h)
    (fun σ eu ev ep eb M' h1 h2 h3 h4 f hf => by
      simp only [YR, BRef.exprs, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> assumption)
    (fun e => by simp [nOneR, BRef.cmax]) (fun eu ev ep eb => by simp [YR, BRef.cmax])
  have oOK : DeclOK ((outBlk k).compile 30) N M :=
    ⟨fun e he => lt_trans (hO1 e he) hBM,
      (show ((outBlk k).compile 30).dims.length = 8 from rfl).le.trans (by norm_num),
      fun idx hidx e he => hO2 idx (idx_bound hidx (dimsN_bound hO1)) e he⟩
  have odOK : DeclOK (Out.outDecl 30 (Round.wE k) (hOut k)) N M :=
    ⟨fun e he => lt_trans (hO3 e he) hBM,
      (show (Out.outDecl 30 (Round.wE k) (hOut k)).dims.length = 1 from rfl).le.trans (by norm_num),
      fun idx hidx e he => hO4 idx (idx_bound hidx (dimsN_bound hO3)) e he⟩
  have dOK := den_declOK k cR N
  have yOK := y_declOK k cR N
  obtain ⟨pb1, pb2, pb3, -⟩ := PA.parse_bounded 0 wP N (N + 1) (by simp) (wP_maxv N [])
  have hPM : (3 * (N + 2) + (N + 1)) ^ 6 < M := by omega
  have hMM : M ≤ M ^ 16 := by
    calc M = M ^ 1 := (pow_one M).symm
      _ ≤ M ^ 16 := Nat.pow_le_pow_right hM1 (by omega)
  have hall : ∀ d ∈ (prog k).decls, (∀ e ∈ d.dims, e.maxv N [] < M) ∧
      (∀ k', ((d.dimsN N).drop k').prod ≤ M ^ 16) ∧
      (∀ idx ∈ indices (d.dimsN N), ∀ e ∈ d.body.exprs, e.maxv N idx < M) := by
    intro d hd
    have gen : DeclOK d N M → (∀ e ∈ d.dims, e.maxv N [] < M) ∧
        (∀ k', ((d.dimsN N).drop k').prod ≤ M ^ 16) ∧
        (∀ idx ∈ indices (d.dimsN N), ∀ e ∈ d.body.exprs, e.maxv N idx < M) :=
      fun ok => ⟨ok.dims, drop_prod_bound hM1 ok.dims ok.len, ok.body⟩
    simp only [prog, decls, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with hp | rfl | rfl | rfl | rfl | rfl
    · exact ⟨fun e he => lt_of_le_of_lt (pb1 d hp e he) hPM,
        fun k' => le_trans (pb2 d hp k') (le_trans hPM.le hMM),
        fun idx hidx e he => lt_of_le_of_lt (pb3 d hp idx hidx e he) hPM⟩
    · exact gen dOK
    · exact gen rOK
    · exact gen yOK
    · exact gen oOK
    · exact gen odOK
  have hsz : ((prog k).decls.map (Decl.sizeN · N)).sum ≤ 32 * M ^ 16 := by
    have := List.sum_le_card_nsmul ((prog k).decls.map (Decl.sizeN · N)) (M ^ 16) (by
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨d, hd, rfl⟩ := hx
      have := (hall d hd).2.1 0
      simpa [Decl.sizeN] using this)
    simpa [decls_len] using this
  obtain ⟨f1, f2, f3⟩ := final_arith B (8 * k + 28 + cR) N (B0_le_pow k cR N) (by omega)
  rw [← hMdef] at f1 f2 f3
  refine ⟨?_, fun d hd e he => ?_, fun d hd k' => ?_, fun d hd idx hidx e he => ?_⟩
  · rw [gatesN_length]; omega
  · exact lt_trans ((hall d hd).1 e he) (by omega)
  · exact lt_of_le_of_lt ((hall d hd).2.1 k') (by omega)
  · exact lt_trans ((hall d hd).2.2 idx hidx e he) (by omega)
end Top
end UC
end CommutativeRankNC.Approximation
end
section
namespace CommutativeRankNC.Approximation
namespace UC
namespace Top
theorem circ_main (hfix : OutBoundedFix) (k : ℕ) (hk : 0 < k) :
    ∃ F : (N : ℕ) → BooleanCircuit N, BooleanNC 3 F ∧
      ∀ (n m : ℕ) (B : Fin m → QMatrix n), ∃ s : ℚ, s ≠ 0 ∧
        EncodesMatrix (booleanEval (F (encodeInput B).length) (encodeInput B))
          (s • iterateMatrix k B (roundSchedule k (encodeInput B).length)) := by
  obtain ⟨c, hc⟩ := bounded_main k hk hfix
  obtain ⟨C, hC, hd⟩ := depth_main k hk
  refine ⟨circuitOf (prog k), adl_nc (prog k) c C hC hc hd, fun n m B => ?_⟩
  obtain ⟨s, hs, hZ⟩ := Z.bridge_proof k B (roundSchedule k (encodeInput B).length)
  refine ⟨s, hs, ?_⟩
  rw [prog_eval k B hk, hZ]
  exact ⟨_, rfl⟩
end Top
end UC
end CommutativeRankNC.Approximation
end


