-- Prove2me | Definitions.hex_4d.hex_c4.Def_DSubmissionAdaptiveNativeFlatMiddleCanonicalRAMB
-- name    : DSubmissionAdaptiveNativeFlatMiddleCanonicalRAMB
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T18:17:32.967176+00:00
-- url     : https://prove2.me/theorems/4dc4a71c-7eab-54e4-b6af-7e1e155dd238
-- title:
--   D module Submission.AdaptiveNative.FlatMiddleCanonicalRAMB
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_f5.hex_9d.Def_DSubmissionAdaptiveNativeFlatMiddleCanonicalRAM

namespace AdaptiveDFT.FlatMiddleCanonicalRAM
open OAI.PowerSaving OAI.PowerSaving.RAM Finset Matrix
open FlatLabelConvolutionRAM (pack)
open AdaptiveSignedRoutingRAM.Butterfly (iterLayers)
noncomputable section

open FlatMiddleSchedulerRAM (capacity chunks peak packet solve RowWalsh)
open AdaptiveAxisPassRAM (Signal ChildPort)
open PreparedFlatMiddleBatchRAM (Traversal)
open MiddleGradeInjectionRAM (Data)
open OAI.PowerSaving.RAM.Ty

/-- The direct fallback takes the same width-and-signal argument as a
recursive Walsh child, allocating and charging each butterfly layer. -/
def direct : Prog false (p w Signal) Signal :=
  .comp (.fork (.atom .fst) (.fork (.atom (.lit 1)) (.atom .snd))) AdaptiveSignedRoutingRAM.Butterfly.direct

theorem direct_ok (k : ℕ) (v : Binary.Bits k → ℂ) :
    (run direct (k,(Binary.bits k).tape v)).OK ((Binary.bits k).tape (Binary.wal (Fin k) *ᵥ v))
      (100*(2^k+1)*(k+1)) (2*2^k+k+4) := by
  let X := (Binary.bits k).tape v
  let cap := 2*2^k+k+4
  have hn : X.len=2^k := rfl
  have hargs : (run (.fork (.atom .fst) (.fork (.atom (.lit 1)) (.atom .snd)) :
      Prog false (p w Signal) (AdaptiveSignedRoutingRAM.Butterfly.DirectInput .left)) (k,X)).OK (k,1,X) 5 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [Code.run,Atom.run,Bill.one,Bill.word,Bill.pass,cap]
  have hd := AdaptiveSignedRoutingRAM.Butterfly.direct_ok .left 1 X k
  rw [hn,one_mul] at hd
  have h := (hargs.pass (f:=fun u => run AdaptiveSignedRoutingRAM.Butterfly.direct u)
    (hd.mono le_rfl (by dsimp [cap]; omega))).pay (t:=1) (Nat.zero_le cap)
  change (run direct (k,X)).OK _ _ _
  rw [←direct_canonical]
  have hk := Nat.two_pow_pos k
  exact h.mono (by ring_nf; omega) le_rfl

/-- Exact canonical output and charged work for the complete prepared adaptive
branch, with `v` arbitrary and every physical traversal billed once. -/
theorem scheduled_ok (h : Handler ChildPort) (low tail W B S K cap : ℕ) (Q : Traversal.T)
    (v : Binary.Bits (low+tail) → ℂ) (Y : ℕ → ℕ → Data) (work : ℕ → ℕ → ℕ)
    (hW : 0<W) (hB : 0<B) (hS : B≤S) (hN : 2^(low+tail)=K*capacity W (2^low) S)
    (hcap : peak W B (2^low) S (2^(low+tail))≤cap)
    (hfinal : 2^(low+tail)+2^low*2^tail+tail+4≤cap)
    (ht : ∀ b<K, ∀ j<chunks B S, (GradeBoundaryLinkRAM.concrete.run h (Q.1,Q.2,
      MiddleBankPackingRAM.packed W B (2^low) S (b*capacity W (2^low) S) (j*B)
        ((Binary.bits (low+tail)).tape v))).OK (Y b j) (work b j) cap)
    (hY : RowWalsh low W B S K ((Binary.bits (low+tail)).tape v) Y) :
    (solve.run h (tail,packet W B (2^low) S Q ((Binary.bits (low+tail)).tape v))).OK
      ((Binary.bits (low+tail)).tape (Binary.wal (Fin (low+tail)) *ᵥ v))
      (9000*(2^(low+tail)+1)+96*(2^(low+tail)+1)*(tail+1)+20+
        ∑ b ∈ range K, ∑ j ∈ range (chunks B S), work b j) cap := by
  rw [←direct_canonical]
  exact (FlatMiddleSchedulerRAM.solve_rows h low tail W B S K cap Q ((Binary.bits (low+tail)).tape v)
    Y work hW hB hS hN rfl hcap hfinal ht hY).1

end
end AdaptiveDFT.FlatMiddleCanonicalRAM


