-- Prove2me | Definitions.hex_25.hex_48.Def_DSubmissionAdaptiveNativeWidthRectangleCacheRAM2
-- name    : DSubmissionAdaptiveNativeWidthRectangleCacheRAM2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:13:48.781535+00:00
-- url     : https://prove2.me/theorems/25485d97-6d78-5c08-b710-dd6fc9a6ebda
-- title:
--   D module Submission.AdaptiveNative.WidthRectangleCacheRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_99.hex_8b.Def_DSubmissionAdaptiveNativeGradeBoundaryPlanRAM2
import Definitions.hex_12.hex_39.Def_DSubmissionAdaptiveNativeLinearMiddleTraversalSetupRAM2
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Build both rectangle families once per width

The cached free family uses the charged polynomial table. These tapes are
shared by all directed grade plans and all data banks at the current width. -/

namespace AdaptiveDFT.WidthRectangleCacheRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty
open LinearAuxiliaryMatrixRAM (seq pair)
open LinearMiddleWidthPlanRAM (m L b q d f W volume)
open LinearMiddleTraversalSetupRAM (Width)
open GradeBoundaryPlanRAM (Caches)
noncomputable section

def alpha (n : ℕ) := q n-2
def colorBits (n : ℕ) := b n-1
def norm (n : ℕ) := (((2:ℂ)^(d n*f n))⁻¹)

theorem queries_pos (n : ℕ) : 0 < m n := (by decide : 0 < 3).trans_le (le_max_left _ _)

theorem bits_pos (n : ℕ) : 0 < b n := by
  let g := AdaptiveWalshRecurrence.linearLabelGap (m n)
  let u := AdaptiveWalshRecurrence.widthBits (m n-1)
  have hL : 2≤L n := le_max_left _ _
  have hg : 0 < g := by change 0 < L n-L n/2; omega
  have hu : 0 < u := Nat.succ_pos _
  change 0 < (u+g-1)/g
  exact Nat.div_pos (by omega) hg

theorem alphabet (n : ℕ) : alpha n+2=2^(colorBits n+1) := by
  have h := bits_pos n
  have hq : 2≤q n := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) h
  have hb : colorBits n+1=b n := by unfold colorBits; omega
  rw [hb, ← show q n=2^b n from rfl]
  unfold alpha
  omega

theorem alpha_even (n : ℕ) : Even (alpha n) := by
  have h := alphabet n
  rw [pow_succ] at h
  exact ⟨2^colorBits n-1, by omega⟩

theorem labels (n : ℕ) : (alpha n+2)^L n=W n := by
  rw [alphabet, ←pow_mul]
  have h := bits_pos n
  have hb : colorBits n+1=b n := by unfold colorBits; omega
  rw [hb, Nat.mul_comm]
  rfl

theorem dim (n : ℕ) : d n=L n*alpha n+2 := by
  unfold d AdaptiveWalshRecurrence.linearMiddleDimension
  rw [Nat.add_comm]
  rfl

def fst {s u v : Ty} (c : Prog false s (p u v)) := c.comp (.atom .fst)
def snd {s u v : Ty} (c : Prog false s (p u v)) := c.comp (.atom .snd)
def lit {s : Ty} (n : ℕ) : Prog false s w := .atom (.lit n)
def sub {s : Ty} (x y : Prog false s w) : Prog false s w :=
  (x.fork y).comp (.atom (.int .sub))

def labelsOf : Prog false Width LinearMiddleWidthPlanRAM.Param := .atom .fst
def geometryOf : Prog false Width LinearMiddleWidthPlanRAM.Four := fst (.atom .snd)
def countsOf : Prog false Width LinearMiddleWidthPlanRAM.Param := fst (snd (.atom .snd))
def dimensionsOf : Prog false Width FlatMiddleSchedulerRAM.Dims := fst (snd (snd (snd (.atom .snd))))
def cols : Prog false Width w := snd (snd countsOf)
def dimension : Prog false Width w := fst (snd (snd geometryOf))
def labelWidth : Prog false Width w := snd (snd labelsOf)
def queries : Prog false Width w := fst labelsOf
def chargedArgs : Prog false Width ChargedPlanBankRAM.Parameters :=
  (labelWidth.fork (sub (fst (snd labelsOf)) (lit 2))).fork (queries.fork cols)
def freeDims : Prog false Width FreePlanBankRAM.Dimensions :=
  (labelWidth.fork (sub (fst (snd geometryOf)) (lit 1))).fork
    ((queries.fork (sub dimension (lit 1))).fork (cols.fork (fst (snd dimensionsOf))))

abbrev ChargedReady := p (p sc FreeRectangleCacheRAM.Scalars) ChargedPlanBankRAM.Cache
abbrev Scaled := p sc (p FreeRectangleCacheRAM.Scalars ChargedPlanBankRAM.Cache)

def normalize : Prog false Width sc := (dimension.fork cols).comp RectangleScaleRAM.compile
def keep : Prog false Scaled ChargedReady :=
  ((.atom .fst : Prog false Scaled sc).fork (fst (.atom .snd))).fork (snd (.atom .snd))
def charged : Prog false Width ChargedReady :=
  (normalize.fork (chargedArgs.comp ChargedPlanBankRAM.compile)).comp keep
def freeArgs : Prog false (p Width ChargedReady) FreePlanBankRAM.Input :=
  ((.atom .fst : Prog false (p Width ChargedReady) Width).comp freeDims).fork (fst (.atom .snd))
def finish : Prog false (p Width ChargedReady) Caches :=
  (snd (.atom .snd)).fork (freeArgs.comp FreePlanBankRAM.compile)

/-- The only invocations of the two family generators in width preparation. -/
def compile : Prog false Width Caches := ((Code.atom .id).fork charged).comp finish

def free (n : ℕ) : FreePlanBankRAM.Layers.T :=
  FreePlanBankRAM.bank (L n) (colorBits n) (m n) (L n*alpha n+1) (f n) (volume n) (norm n)
    (LinearChargedCoefficientsRAM.products (L n))

def output (n : ℕ) : Caches.T :=
  (ChargedPlanBankRAM.family (L n) (alpha n) (m n) (f n) (alpha_even n),free n)

def work (n : ℕ) :=
  ChargedPlanBankRAM.cost (L n) (alpha n) (m n) (f n) +
    FreePlanBankRAM.work (L n) (alpha n) (colorBits n) (m n) (f n) +
    15*(d n*f n+1)+200

def cap (n : ℕ) :=
  ChargedPlanBankRAM.cap (L n) (alpha n) (m n) (f n) +
    FreePlanBankRAM.cap (L n) (alpha n) (colorBits n) (m n) (f n) +
    d n*f n+L n+b n+q n+m n+volume n+d n+f n

theorem compile_ok (n : ℕ) :
    (run compile (LinearMiddleWidthPlanRAM.layout n)).OK (output n) (work n) (cap n) := by
  let U := LinearMiddleWidthPlanRAM.layout n
  let C := cap n
  let P := LinearChargedCoefficientsRAM.products (L n)
  let K := (output n).1
  let D : ChargedReady.T := ((norm n,P),K)
  have hcap : ChargedPlanBankRAM.cap (L n) (alpha n) (m n) (f n) ≤ C := by
    unfold C cap
    omega
  have hfreecap : FreePlanBankRAM.cap (L n) (alpha n) (colorBits n) (m n) (f n) ≤ C := by
    unfold C cap
    omega
  have hscale : d n*f n≤C := by unfold C cap; omega
  have hTwo : 2 ≤ C := by have : 3 ≤ m n := le_max_left _ _; unfold C cap; omega
  have hQ : q n ≤ C + 2 := by unfold C cap; omega
  have hB : b n ≤ C + 1 := by unfold C cap; omega
  have hdim : L n*alpha n < C := by unfold C cap; have := dim n; omega
  have hA : (run chargedArgs U).OK ((L n,alpha n),m n,f n) 34 C := by
    refine ⟨rfl,?_,?_,?_⟩ <;>
      simp [chargedArgs,sub,lit,fst,snd,queries,cols,labelWidth,labelsOf,countsOf,U,
        LinearMiddleWidthPlanRAM.layout,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pass,Bill.pay,
        hTwo,hQ]
  have hn : (run (dimension.fork cols) U).OK (d n,f n) 21 C := by
    refine ⟨rfl,?_,?_,?_⟩ <;>
      simp [dimension,cols,geometryOf,countsOf,fst,snd,U,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have hK := seq hA ((ChargedPlanBankRAM.compile_ok (L n) (alpha n) (m n) (f n) (alpha_even n)).mono le_rfl hcap)
  have hN := seq hn ((RectangleScaleRAM.compile_ok (d n) (f n)).mono le_rfl hscale)
  have hkeep : (run keep (norm n,P,K)).OK D 9 C := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [keep,fst,snd,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have hR := seq (pair hN hK) hkeep
  have hF : (run freeArgs (U,D)).OK
      (FreePlanBankRAM.input (L n) (colorBits n) (m n) (L n*alpha n+1) (f n) (volume n) (norm n) P)
      78 C := by
    have he : d n-1=L n*alpha n+1 := by rw [dim]; omega
    refine ⟨?_,?_,?_,?_⟩ <;>
      simp [freeArgs,freeDims,dimension,cols,labelWidth,labelsOf,geometryOf,countsOf,dimensionsOf,queries,
        FreePlanBankRAM.input,fst,snd,sub,lit,D,U,LinearMiddleWidthPlanRAM.layout,FlatMiddleSchedulerRAM.dims,
        Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pass,Bill.pay,colorBits,hB,hdim,he]
  have hBank := seq hF ((FreePlanBankRAM.compile_ok (L n) (alpha n) (colorBits n) (m n) (f n)
    (volume n) (alpha_even n) (alphabet n) (norm n) P).mono le_rfl hfreecap)
  have hRead : (run (snd (.atom .snd) : Prog false (p Width ChargedReady) ChargedPlanBankRAM.Cache)
      (U,D)).OK K 3 C := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [snd,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  exact (seq (pair (f:=.atom .id) (Bill.one_ok U C) hR) (pair hRead hBank)).mono
    (by unfold work; omega) le_rfl

set_option maxHeartbeats 800000 in
theorem free_geometry (n : ℕ) {u : ℕ} (hu : u < (free n).len) {i : ℕ}
    (hi : i < (FreePlanFragmentsRAM.atLayer (free n) u).len) :
    FreeRectangleCacheRAM.Fits (m n) (W n) (FreePlanFragmentsRAM.atRow (free n) u i) ∧
      FreeRectangleCacheRAM.BundleShape (m n) (d n-1) (f n) (volume n) (2^((2*u+1)*colorBits n))
        (FreePlanFragmentsRAM.atRow (free n) u i) := by
  have hu' : u < LinearFreeDescriptorsRAM.oddCount (L n) := hu
  let hLayer := FreePlanBankRAM.rowCount (L n) (colorBits n) (2*u+1)
  have hr : FreePlanFragmentsRAM.atLayer (free n) u =
      Tape.tab hLayer (FreePlanBankRAM.row (L n) (colorBits n) (m n) (L n*alpha n+1)
        (f n) (volume n) (2*u+1) (norm n) (LinearChargedCoefficientsRAM.products (L n))) := by
    simp only [FreePlanFragmentsRAM.atLayer,free,FreePlanBankRAM.bank,Tape.look_tab,if_pos hu',hLayer]
  have hi' : i < hLayer := by simpa only [hr,Tape.len_tab] using hi
  rw [FreePlanFragmentsRAM.atRow,hr,Tape.look_tab,if_pos hi',←labels]
  have hd : d n-1=L n*alpha n+1 := by rw [dim]; omega
  rw [hd]
  exact (FreePlanBankRAM.row_ok (L n) (alpha n) (colorBits n) (m n) (f n) (volume n) u i
    (alpha_even n) (alphabet n) (norm n) (LinearChargedCoefficientsRAM.products (L n)) hu' hi').2

theorem free_fits (n : ℕ) {u : ℕ} (hu : u < (free n).len) {i : ℕ}
    (hi : i < (FreePlanFragmentsRAM.atLayer (free n) u).len) :
    FreeRectangleCacheRAM.Fits (m n) (W n) (FreePlanFragmentsRAM.atRow (free n) u i) :=
  (free_geometry n hu hi).1

end
end AdaptiveDFT.WidthRectangleCacheRAM


