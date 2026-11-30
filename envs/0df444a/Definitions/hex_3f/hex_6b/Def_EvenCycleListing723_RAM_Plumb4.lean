-- Prove2me | Definitions.hex_3f.hex_6b.Def_EvenCycleListing723_RAM_Plumb4
-- name    : EvenCycleListing723_RAM_Plumb4
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T07:20:15.249212+00:00
-- url     : https://prove2.me/theorems/3f6b16bc-c626-4c59-9a57-a7a0f0991617
-- title:
--   Word-RAM plumbing IV: from a light-language run to a listing execution
-- statement:
--   Using the proved compiler `Light.Compiler.compileProgram_correct`, a terminating run of a light-language program that leaves the address, length and stride of an output block in cells $0,1,2$ and returns $-1$ yields an actual halting execution of the patched compiled program writing the listing to cells $-1,-2,\dots$, within the compiled step count plus $8N+10$.
--
--   **Formalization Note** Supporting module of the formal proof of `EvenCycleListing723.Main.ram_listing`.
-- source:
--   Neha Pant and Virginia Vassilevska Williams, Listing Even Cycles Even Faster, STOC 2027 submission #723, pp.4-8 (Section 3, Lemma 3.1, proof of Theorem 1.1), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/723.pdf; color coding: Alon-Yuster-Zwick JACM 1995

import Definitions.hex_85.hex_08.Def_EvenCycleListing723_RAM_Plumb3

set_option autoImplicit false

namespace ECL
open EndStatement (Instr exec)
open Light Light.Compiler

/-- The final machine program built from a light program `LP` with main procedure `p0`. -/
def patched (LP : Light.Program) (p0 : ℕ) : List Instr :=
  let Pc := compileProgram LP p0 false
  Pc.map (fixAcc cRESULT Pc.length) ++ copyCode Pc.length

def finalProg (LP : Light.Program) (p0 : ℕ) : List TrulySubcubicAPSP.Instr :=
  (patched LP p0).map tr

/-- Setup of the copy loop: six straight-line instructions. -/
theorem copy_setup {W : ℕ} (P : List Instr) (m : ℤ → BitVec W) (B N S : ℕ)
    (h0 : m 0 = wd W B) (h1 : m 1 = wd W N) (h2 : m 2 = wd W S) :
    ∃ mj, ∀ f, exec (P ++ copyCode P.length) (f + 6) P.length m =
        exec (P ++ copyCode P.length) f (P.length + 6) mj ∧ CopyInv m mj B N S 0 := by
  have e0 : (P ++ copyCode P.length).getD (P.length + 0) .reject = .one 3 := by rw [getD_copy]; rfl
  have e1 : (P ++ copyCode P.length).getD (P.length + 1) .reject = .sub 4 3 3 := by rw [getD_copy]; rfl
  have e2 : (P ++ copyCode P.length).getD (P.length + 2) .reject = .sub 5 4 3 := by rw [getD_copy]; rfl
  have e3 : (P ++ copyCode P.length).getD (P.length + 3) .reject = .add 6 0 4 := by rw [getD_copy]; rfl
  have e4 : (P ++ copyCode P.length).getD (P.length + 4) .reject = .add 7 1 4 := by rw [getD_copy]; rfl
  have e5 : (P ++ copyCode P.length).getD (P.length + 5) .reject = .add 8 5 4 := by rw [getD_copy]; rfl
  rw [show P.length = P.length + 0 by rfl] at *
  set m1 := (fun x => if x = (3:ℤ) then (1 : BitVec W) else m x) with hm1
  obtain ⟨a1, b1⟩ := @sx_upd W m 3 1
  rw [← hm1] at a1 b1
  set m2 := (fun x => if x = (4:ℤ) then m1 3 - m1 3 else m1 x) with hm2
  obtain ⟨a2, b2⟩ := @sx_upd W m1 4 (m1 3 - m1 3)
  rw [← hm2] at a2 b2
  set m3 := (fun x => if x = (5:ℤ) then m2 4 - m2 3 else m2 x) with hm3
  obtain ⟨a3, b3⟩ := @sx_upd W m2 5 (m2 4 - m2 3)
  rw [← hm3] at a3 b3
  set m4 := (fun x => if x = (6:ℤ) then m3 0 + m3 4 else m3 x) with hm4
  obtain ⟨a4, b4⟩ := @sx_upd W m3 6 (m3 0 + m3 4)
  rw [← hm4] at a4 b4
  set m5 := (fun x => if x = (7:ℤ) then m4 1 + m4 4 else m4 x) with hm5
  obtain ⟨a5, b5⟩ := @sx_upd W m4 7 (m4 1 + m4 4)
  rw [← hm5] at a5 b5
  set m6 := (fun x => if x = (8:ℤ) then m5 5 + m5 4 else m5 x) with hm6
  obtain ⟨a6, b6⟩ := @sx_upd W m5 8 (m5 5 + m5 4)
  rw [← hm6] at a6 b6
  have v13 : m1 3 = wd W 1 := by rw [a1, wd_one]
  have v24 : m2 4 = wd W 0 := by rw [a2, v13, wd_sub]; simp
  have v23 : m2 3 = wd W 1 := by rw [b2 3 (by omega), v13]
  have v35 : m3 5 = wd W (-1) := by rw [a3, v24, v23, wd_sub]; simp
  have v34 : m3 4 = wd W 0 := by rw [b3 4 (by omega), v24]
  have v33 : m3 3 = wd W 1 := by rw [b3 3 (by omega), v23]
  have v30 : m3 0 = wd W B := by rw [b3 0 (by omega), b2 0 (by omega), b1 0 (by omega), h0]
  have v31 : m3 1 = wd W N := by rw [b3 1 (by omega), b2 1 (by omega), b1 1 (by omega), h1]
  have v32 : m3 2 = wd W S := by rw [b3 2 (by omega), b2 2 (by omega), b1 2 (by omega), h2]
  refine ⟨m6, fun f => ⟨?_, ?_⟩⟩
  · rw [show f + 6 = f + 1 + 1 + 1 + 1 + 1 + 1 by ring, ex_one e0]
    rw [show P.length + 0 + 1 = P.length + 1 by omega, ex_sub e1,
      show P.length + 1 + 1 = P.length + 2 by omega, ex_sub e2,
      show P.length + 2 + 1 = P.length + 3 by omega, ex_add e3,
      show P.length + 3 + 1 = P.length + 4 by omega, ex_add e4,
      show P.length + 4 + 1 = P.length + 5 by omega, ex_add e5,
      show P.length + 5 + 1 = P.length + 0 + 6 by omega]
  · constructor
    · rw [b6 2 (by omega), b5 2 (by omega), b4 2 (by omega), v32]
    · rw [b6 3 (by omega), b5 3 (by omega), b4 3 (by omega), v33]
    · rw [b6 5 (by omega), b5 5 (by omega), b4 5 (by omega), v35]
    · rw [b6 6 (by omega), b5 6 (by omega), a4, v30, v34, wd_add]; simp
    · rw [b6 7 (by omega), a5, b4 1 (by omega), b4 4 (by omega), v31, v34, wd_add]; simp
    · rw [a6, b5 5 (by omega), b4 5 (by omega), b5 4 (by omega), b4 4 (by omega), v35, v34, wd_add]
      simp
    · intro a ha
      rw [b6 a (by omega), b5 a (by omega), b4 a (by omega), b3 a (by omega), b2 a (by omega),
        b1 a (by omega)]
    · intro i hi; omega

end ECL

namespace ECL
open EndStatement (Instr exec)
open Light Light.Compiler
open EvenCycleListing723.Main

theorem inR_of_abs {W : ℕ} {x : ℤ} {b : ℤ} (hx : |x| ≤ b) (hb : 2 * b < 2 ^ W) : InR W x := by
  unfold InR; constructor <;> cases abs_le.mp hx <;> omega

theorem loadWords_eq (W : ℕ) (ws : List ℤ) :
    TrulySubcubicAPSP.loadWords W ws = EndStatement.loadWords W ws := rfl

theorem plumb_main {k n W : ℕ} (G : SimpleGraph (Fin n)) (LP : Light.Program) (p0 : ℕ)
    (lim : Limits) (σ' : State) (c : ℕ)
    (hex : Exec lim LP 0 (mainStmt p0) ⟨frame [0, 0, 0], memOf (graphInput G)⟩ σ' c)
    (hfit : Fits W lim (dispPos LP false) (stackCells LP lim))
    (hin : ∀ a, |memOf (graphInput G) a| ≤ lim.word) (hw0 : 0 ≤ lim.word)
    (hret : σ'.loc 0 = -1)
    (B N S : ℕ) (L : List (List (Fin n))) (hB : 10 ≤ B)
    (h0 : σ'.mem 0 = B) (h1 : σ'.mem 1 = N) (h2 : σ'.mem 2 = S) (hN : N = 1 + L.flatten.length)
    (hcnt : σ'.mem B = L.length)
    (hflat : ∀ i (hi : i < L.flatten.length), σ'.mem (B + S * (i + 1)) = ((L.flatten[i]).val : ℤ))
    (hcorr : correctListing G k L) (hsp : B + S * N + N + 2 ≤ lim.space) :
    ∃ t, t ≤ ramSteps LP false c + 8 * N + 10 ∧ haltsListing (finalProg LP p0) k G W t := by
  set m0 : ℤ → BitVec W := EndStatement.loadWords W (graphInput G) with hm0
  have hInput : Input lim (memOf (graphInput G)) 0 0 m0 := by
    refine ⟨⟨fun a => ?_, hin⟩, ?_, ?_, by simpa using hw0, by simpa using hw0⟩
    · simp [hm0, EndStatement.loadWords, memOf]
    · simp [hm0, EndStatement.loadWords, cARG1]
    · simp [hm0, EndStatement.loadWords, cARG2]
  obtain ⟨m', hrun, hout⟩ := compileProgram_correct hex hfit hInput
  simp only [verdictOf, Bool.not_false, Bool.true_or] at hrun
  set Pc := compileProgram LP p0 false with hPc
  obtain ⟨t₁, pc₁, ht₁, hpc₁, hacc, hsim⟩ :=
    exec_patched Pc (copyCode Pc.length) cRESULT Pc.length _ _ _ _ hrun
  set PM := Pc.map (fixAcc cRESULT Pc.length) with hPM
  have hlen : PM.length = Pc.length := by simp [hPM]
  have hPF : patched LP p0 = PM ++ copyCode PM.length := by
    rw [hlen]; rfl
  -- the jump at the former accept
  have hget : (PM ++ copyCode PM.length).getD pc₁ .reject = .bltz cRESULT Pc.length := by
    rw [getD_append_left' _ _ _ (by simpa [hlen] using hpc₁)]
    rw [show (Instr.reject) = fixAcc cRESULT Pc.length .reject from rfl, List.getD_map, hacc]
    rfl
  have hres : (m' cRESULT).toInt < 0 := by rw [hout.result, hret]; omega
  -- memory facts
  have hrep := hout.holds.rep
  have hbd := hout.holds.bounded
  have hspW : 2 * (lim.space : ℤ) < 2 ^ W := hfit.space
  have hwW : 2 * lim.word < 2 ^ W := by have := hfit.word; omega
  have m0B : m' 0 = wd W B := by have := hrep 0; simp only [Nat.cast_zero] at this; rw [this, h0]
  have m1N : m' 1 = wd W N := by have := hrep 1; simp only [Nat.cast_one] at this; rw [this, h1]
  have m2S : m' 2 = wd W S := by have := hrep 2; simp only [Nat.cast_ofNat] at this; rw [this, h2]
  obtain ⟨mj, hsetup⟩ := copy_setup PM m' B N S m0B m1N m2S
  have hSN : (0:ℤ) ≤ S * N := by positivity
  have hsp' : (B : ℤ) + S * N + N + 2 ≤ lim.space := by exact_mod_cast hsp
  have hR : ∀ v : ℤ, -((N : ℤ) + 2) ≤ v → v ≤ B + S * N + N + 1 → InR W v := by
    intro v h1 h2
    exact inR_of_abs (b := lim.space) (abs_le.mpr ⟨by omega, by omega⟩) hspW
  obtain ⟨mf, hloop, hcopy⟩ := copy_loop PM m' B N S hB hR N 0 mj (by omega) (hsetup 0).2
  refine ⟨t₁ + (1 + (8 * N + 3 + 6)), ?_, mf, L, ?_, ?_, hcorr⟩
  · have : t₁ < ramSteps LP false c := ht₁
    omega
  · -- the run
    unfold runFromInput finalProg
    rw [exec_tr, loadWords_eq, ← hm0, hPF]
    have hsim' := hsim (1 + (8 * N + 3 + 6))
    rw [← hlen] at hsim'
    rw [hsim', add_comm 1, ex_bltz_t hget hres, ← hlen, (hsetup (8 * N + 3)).1]
    exact hloop
  · constructor
    · have := hcopy 0 (by omega)
      simp only [Nat.cast_zero, zero_add, add_zero, mul_zero] at this
      rw [this]
      have e := hrep B
      rw [e, hcnt, toInt_wd (inR_of_abs (b := lim.word) (by rw [← hcnt]; exact hbd B) hwW)]
    · intro i hi
      have := hcopy (i + 1) (by omega)
      rw [show -(((i + 1 : ℕ) : ℤ) + 1) = -((i : ℤ) + 2) by push_cast; ring] at this
      rw [this]
      have e := hrep (B + S * (i + 1))
      rw [show ((B : ℤ) + S * ((i + 1 : ℕ) : ℤ)) = ((B + S * (i + 1) : ℕ) : ℤ) by push_cast; ring, e]
      rw [hflat i hi, toInt_wd (inR_of_abs (b := lim.word) (by rw [← hflat i hi]; exact hbd _) hwW)]

end ECL


