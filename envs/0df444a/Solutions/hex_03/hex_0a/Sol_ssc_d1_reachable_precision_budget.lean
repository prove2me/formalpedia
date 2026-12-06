-- Prove2me | solution 1 for ssc_d1_reachable_precision_budget
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:57.43551+00:00
-- url     : https://prove2.me/submissions/5206d2e3-2473-4caf-b567-51f8edcdfa5e

import Definitions.hex_c4.hex_7e.Def_SscFiniteCalls
import Theorems.hex_6c.hex_7c.Thm_ssc_d1_accepted_plan
private theorem growth {A : Type} {G : Ssc.D1.PortNetwork A} (P : Ssc.D1.CallPlacement G)
    (s depth p : ℕ) (qual : P.Quantitative s depth) (t : Ssc.D1.Grid P.a) :
    Ssc.D1.nodePrecision P.u G.edges p t ≤ p+32*G.edges*s := by
  let M := G.edges
  let u := P.u
  have room : 2^P.a≤s := (Nat.le_self_pow (by decide : 1000≠0) _).trans qual.2.2.2.2.1
  have width : P.a+1≤2^P.a := Nat.lt_two_pow_self
  have up : 0<u := P.positive
  have factor : (3*M+u-1)/u≤3*M := by
    apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul up).2
    have h := Nat.le_mul_of_pos_right (3*M) up
    calc
      3*M+u-1 < 3*M+u := Nat.sub_lt (by omega) (by decide)
      _ ≤ 3*M*u+u := Nat.add_le_add_right h u
      _ = _ := (Nat.succ_mul (3*M) u).symm
  have weight : 2^(P.a-Ssc.D1.gridLevel t)≤s := (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)).trans room
  have gain : 8*((3*M+u-1)/u)*2^(P.a-Ssc.D1.gridLevel t)≤8*(3*M)*s :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ factor) weight
  have noise : 8*M*(P.a+1)≤8*M*s := Nat.mul_le_mul_left _ (width.trans room)
  change p+8*((3*M+u-1)/u)*2^(P.a-Ssc.D1.gridLevel t)+8*M*(P.a+1)≤p+32*M*s
  nlinarith only [gain,noise]

theorem solution {f : Polynomial ℤ} (mon : f.Monic) (d k s : ℕ)
    (low : ∀ v, Vector (ZMod (2^v)) (d+1)) (root : Ssc.D1.PortNetwork (Ssc.D1.integralTower f (k+1))) (prec : ℕ)
    {depth G p} (call : Ssc.D1.FiniteCall mon d k s low root prec depth G p) :
    depth+G.edges≤root.edges ∧ p+64*G.edges*s≤prec+64*root.edges*s := by
  induction call with
  | start => exact ⟨by simp,le_rfl⟩
  | @next depth G p parent P chosen bound t act w g β ih =>
    let L := P.layout t act
    let H := P.blockChild mon low p t act w g β
    let v := Ssc.D1.nodePrecision P.u G.edges p t
    have qual := ssc_d1_accepted_plan s depth G P chosen
    have sh : 8*H.edges≤G.edges := qual.2.2.2.2.2 L.coord g
    have lt : H.edges<G.edges := P.shrink L.coord g
    have half : H.edges*2≤G.edges := by omega
    have spare := Nat.mul_le_mul_right (32*s) half
    have inc : v≤p+32*G.edges*s := growth P s depth p qual t
    change depth+1+H.edges≤root.edges ∧ v+64*H.edges*s≤prec+64*root.edges*s
    exact ⟨by omega,by nlinarith only [spare,inc,ih.2]⟩
