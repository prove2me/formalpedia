-- Prove2me | Definitions.hex_e6.hex_1f.Def_LindbladStructLearn_Learner11
-- name    : LindbladStructLearn_Learner11
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T06:24:31.799188+00:00
-- url     : https://prove2.me/theorems/e61fc337-ebcf-5ae1-8aad-df1339280fc4
-- title:
--   The Theorem 1.1 learner program with the rooted-Ursell error map, and its specifications
-- statement:
--   This file defines the learner program of Theorem 1.1 on the mission's log-cost RAM model, together with the specification functions used to prove it correct. The program `prog11 k` implements Algorithm 4 of the source, with the error map replaced by the rooted-Ursell error map $\widehat F_K$ (`Urs.FKhat`, from `Definitions.Def_LindbladStructLearn_Urs`).
--
--   **The program.** `prog11 k` reuses Phase I of the earlier learner `prog55 k` (estimating every $k$-local Pauli–Fourier coefficient of $e^{t\mathcal L}$ at $t=c_0/g$ to accuracy $t\eta$) and replaces its post-processing by:
--
--   1. a preamble `PRE11a`, `PRE11b k` that computes $T=\lceil\log_2(g/\varepsilon)\rceil$, $t=c_0/g$ and $\eta=\eta_{11}=\frac gd\,2^{-T}\frac1{C_1c_0}$ (`T11`, `eta11`, `c0K11`, `C1K11`);
--   2. an initialization block `INIT11 k` (initial estimate $x^{(0)}=0$, precisions $\tau_0,\rho_0$, lookup tables);
--   3. an update block `UPD11 k`, executed $T$ times after fresh Phase-II measurements, made of four passes over the $K=K_c(k,n)$ records: `PASS1` (form $t\,x+\ell$), `PASS2 k` (the rounded Ursell error map: subset data `EPm`, rooted Ursell transform `KUm`, rounding, specification `Zspec`), `PASS3 k` (multiplication by the explicit inverse of the transfer matrix through column lists `pushW`, `pushX`, `pushAll`, specification `Wspec`) and `PASS4` (rounding and write-back, `Xv`, `xNew`).
--
--   **Specifications and invariants.** `UCtx` is the register/memory context of the update phase; `DInv11` is the loop invariant at the start of round $j$ (estimate stored in the records, precisions $g/(2^j\cdot800\cdot16^kd)$ and $g/(2^j\cdot4d)$, Phase I data, durations); `step11` and `it11` are the mathematical iterates of Algorithm 4; `ffin11` is the success indicator; `Br11`, `Ntot11`, `updCost11`, `initCost11`, `cEP`, `cP2`, `cP3` are the step budgets; `D1K`, `D2K` are the constants of the evolution-time bounds; `Prog11Placed` records where the blocks sit in the program.
--
--   **Formalization Note** Self-contained Lean code importing `Definitions.Def_LindbladStructLearn_Urs`. A few elementary lemmas used inside definitions (well-formedness of record indices, `isIdx_pair`, and the support-size lemmas in namespace `D6L` it needs) are included, since `idxOf` packages a proof.
-- source:
--   Lewis–Tang–Wright, Learning the structure of open quantum systems, arXiv:2606.30358, Theorem 1.1 and Algorithm 4 (Section 5); corrected via the rooted Ursell transform

import Mathlib
import Definitions.hex_d5.hex_8d.Def_LindbladStructLearn_Urs

set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
noncomputable section

namespace LindbladStructLearn.AAux
end LindbladStructLearn.AAux
namespace LindbladStructLearn.Gibbs
end LindbladStructLearn.Gibbs
namespace LindbladStructLearn.Mach
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach.A1
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.B
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.M11
end LindbladStructLearn.Mach.M11
namespace LindbladStructLearn.Mach.M11.PD
end LindbladStructLearn.Mach.M11.PD
namespace LindbladStructLearn.Mach.S13
end LindbladStructLearn.Mach.S13
namespace LindbladStructLearn.Rec
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Supplement
end LindbladStructLearn.Supplement
namespace LindbladStructLearn.Supplement.H511
end LindbladStructLearn.Supplement.H511
namespace LindbladStructLearn.Supplement.H513
end LindbladStructLearn.Supplement.H513
namespace LindbladStructLearn.Urs
end LindbladStructLearn.Urs

namespace LindbladStructLearn.Mach.M11.D6L
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Mach.A1 LindbladStructLearn.Rec
variable {k n : ℕ} {D : ℕ → ℕ}

lemma site_lt (hD : InRange k n D) (r : ℕ) (hr : r < k) : D (1 + r) < n := by
  have := hD (1 + r) (by omega)
  rwa [rad, if_neg (by omega), if_pos (by omega)] at this

def sig (hD : InRange k n D) (r : Fin (D 0)) : Fin n :=
  ⟨D (1 + r), site_lt hD r (lt_of_lt_of_le r.2 (s_le hD))⟩

lemma sig_inj (hD : InRange k n D) (hv : validD k D) : Function.Injective (sig hD) := by
  intro r r' h
  have := congrArg Fin.val h
  exact Fin.ext (site_inj hv (s_le hD) r.2 r'.2 this)

def sigE (hD : InRange k n D) (hv : validD k D) : Fin (D 0) ↪ Fin n := ⟨sig hD, sig_inj hD hv⟩

lemma supp_eq (hD : InRange k n D) (hv : validD k D) :
    pairSupport (pairOf n k D) = Finset.univ.map (sigE hD hv) := by
  have hs := s_le hD
  ext i
  rw [mem_pairSupport]
  simp only [Finset.mem_map, Finset.mem_univ, true_and]
  by_cases hex : ∃ r < D 0, D (1 + r) = i
  · obtain ⟨r, hr, he⟩ := hex
    have h := pairOf_site hD hv r hr i he.symm
    rw [h.1, h.2]
    refine ⟨fun _ => ⟨⟨r, hr⟩, Fin.ext he⟩, fun _ => ?_⟩
    have hnz := ((hv r (by omega)).2 hr).1
    by_contra hc
    push Not at hc
    apply hnz
    have a := congrArg Fin.val hc.1
    have b := congrArg Fin.val hc.2
    rw [L1_val hD r (by omega)] at a
    rw [L2_val hD r (by omega)] at b
    exact ⟨a, b⟩
  · push Not at hex
    have h := pairOf_off (k := k) i hex
    rw [h.1, h.2]
    simp only [ne_eq, not_true_eq_false, or_self, false_iff, not_exists]
    intro r hr
    exact hex r r.2 (congrArg Fin.val hr)

theorem card_pairOf (hD : InRange k n D) (hv : validD k D) :
    (pairSupport (pairOf n k D)).card = D 0 := by
  rw [supp_eq hD hv, Finset.card_map, Finset.card_univ, Fintype.card_fin]


end LindbladStructLearn.Mach.M11.D6L


namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
def Eext (n k : ℕ) (e : Idx n k → ℂ) (P : Pauli n × Pauli n) : ℂ :=
  if P.1 = 0 then (if P.2 = 0 then 1 else
    - ∑ A ∈ (paulisOn (support P.2)).erase 0, pauliPhase A P.2 * ext e (A, pauliProd A P.2))
  else ext e P
end LindbladStructLearn.Urs

namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
def Khat (n k : ℕ) (e : Idx n k → ℂ) : Idx n k → ℂ :=
  fun a => urs (fun U => Eext n k e (rpair U a.1)) (pairSupport a.1)
end LindbladStructLearn.Urs

namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
def FKhat (n k : ℕ) (t : ℝ) (ex el : Idx n k → ℂ) : Idx n k → ℂ :=
  fun a => (Khat n k ex a - Khat n k el a) / (t : ℂ)
end LindbladStructLearn.Urs

namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
variable {n k : ℕ}
def CK (k : ℕ) : ℝ := uL k (4 * 4 ^ k) * 4 ^ k
end LindbladStructLearn.Urs

namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
def KKq (k : ℕ) : ℝ :=
  32 + 48 * 3 * k * (uc k * 16 ^ k) + 3 * 16 ^ k * CG k +
    384 * 21 * k ^ 2 * uD k * (uc k * 16 ^ k) ^ 2
end LindbladStructLearn.Urs

namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
def c0K (k : ℕ) : ℝ := min (1 / (1000 * 16 ^ k * KKq k)) (1 / (36 * k))
end LindbladStructLearn.Urs

namespace LindbladStructLearn.Urs
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Gibbs LindbladStructLearn.AAux
def C1K (k : ℕ) : ℝ := 384000 * 256 ^ k * (CK k + 1) / c0K k
end LindbladStructLearn.Urs

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def zb (k z : ℕ) : ℤ := -10 - (z : ℤ) * (4 * k + 8)
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def CLR (k z : ℕ) : Stmt2 := sq [ps 450 (zb k z), ps 451 0, .loop 46 451 (sq [ist 450 10, pde 450, pin 451]),
  ist 450 10]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def INC (k z : ℕ) : Stmt2 := sq [ps 450 1, ps 451 (zb k z),
  .loop 450 10 (sq [ild 452 451, .ite 452 10 (sq [ist 451 11, ps 450 0]) (sq [ist 451 10, pde 451])])]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def INC4 (k z : ℕ) : Stmt2 := sq [ps 450 1, ps 451 (zb k z),
  .loop 450 10 (sq [ild 452 451, .ite 452 45 (sq [pin 452, ist 451 452, ps 450 0]) (sq [ist 451 10, pde 451])])]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def POW2 : Stmt2 := sq [ps 432 1, ps 536 0, .loop 431 536 (sq [pad 432 432 432, pin 536])]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def lookBody : Stmt2 := sq [ild 443 442, psb 444 441 443, ild 445 444, pad 440 440 445, psb 441 441 405,
  pde 442, pin 446]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def LOOK (k z : ℕ) : Stmt2 := sq [pcp 440 12, pin 440, ps 441 (zb k 5), ps 442 (zb k z), ps 446 0,
  .loop 447 446 lookBody]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def IDXT : Stmt2 := sq [ild 431 410, ps 430 0, .ite 431 46 (sq [pcp 465 410, pin 465, pad 465 465 46, ps 466 0,
  .loop 431 466 (sq [ild 467 465, .ite 467 10 skp (ps 430 1), pin 465, pin 466])]) skp]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def rCopy : Stmt2 := sq [ild 462 453, ist 456 462, ild 462 454, ist 457 462, .ite 462 10 skp (ps 436 0),
  ild 462 455, ist 458 462, .ite 462 10 skp (ps 437 0), pde 456, pde 457, pde 458, pin 435]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def rBody : Stmt2 := sq [ild 461 459, .ite 461 10 skp rCopy, pin 453, pin 454, pin 455, pde 459, pin 460]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def zFill (a b c cnt : ℕ) : Stmt2 := .loop 46 cnt (sq [ist a 10, ist b 10, ist c 10, pde a, pde b, pde c, pin cnt])
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def RESTR (k z : ℕ) : Stmt2 := sq [ps 435 0, ps 436 1, ps 437 1, pcp 453 410, pin 453, pad 454 453 46,
  pad 455 454 46, ps 456 (zb k 0 - 1), ps 457 (zb k 0 - 1 - k), ps 458 (zb k 0 - 1 - 2 * k), ps 459 (zb k z),
  ps 460 0, .loop 431 460 rBody, pcp 463 435, zFill 456 457 458 463, ps 464 (zb k 0), ist 464 435]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def P1BODY : Stmt2 := sq [pad 413 410 18, pde 413, pde 413, rld 420 413, pin 413, rld 421 413,
  pcp 414 410, pin 414, rld 422 414, pin 414, rld 423 414,
  rmu 425 532 420, rad 425 425 422, rmu 426 532 421, rad 426 426 423,
  psb 416 410 402, rst 416 425, pin 416, rst 416 426, pin 416, pin 416, pin 416, rst 416 550, pin 416, rst 416 550,
  pad 410 410 18, pin 411]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def PASS1 : Stmt2 := sq [pcp 410 12, pin 410, ps 411 0, .loop 14 411 P1BODY]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def EPONE : Stmt2 := sq [rcn 470 1, rcn 471 0, rcn 472 1, rcn 473 0]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def EPLOOK (k : ℕ) : Stmt2 := sq [LOOK k 0, psb 448 440 402, rld 470 448, pin 448, rld 471 448,
  pcp 449 440, pin 449, rld 472 449, pin 449, rld 473 449]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def tpStep : Stmt2 := sq [ild 485 478, ist 481 485, ild 486 480, ist 482 486, ild 487 479, pad 488 486 486,
  pad 488 488 488, pad 488 488 487, pad 489 488 47, ild 490 489, ist 483 490, ps 491 20, pad 489 488 491,
  ild 490 489, pad 476 476 490, .ite 476 43 skp (psb 476 476 47), pde 478, pde 479, pde 480, pde 481, pde 482,
  pde 483, pin 484]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def TPBUILD (k : ℕ) : Stmt2 := sq [ps 476 0, ps 477 (zb k 4), ist 477 435, ps 478 (zb k 0 - 1),
  ps 479 (zb k 0 - 1 - 2 * k), ps 480 (zb k 3), ps 481 (zb k 4 - 1), ps 482 (zb k 4 - 1 - k),
  ps 483 (zb k 4 - 1 - 2 * k), ps 484 0, .loop 435 484 tpStep, pcp 492 435, zFill 481 482 483 492]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def ROTSUB : Stmt2 :=
  .ite 476 10 (sq [rsu 470 470 493, rsu 471 471 494, rsu 472 472 495, rsu 473 473 496])
    (.ite 476 11 (sq [rad 470 470 494, rsu 471 471 493, rad 472 472 496, rsu 473 473 495])
      (.ite 476 45 (sq [rad 470 470 493, rad 471 471 494, rad 472 472 495, rad 473 473 496])
        (sq [rsu 470 470 494, rad 471 471 493, rsu 472 472 496, rad 473 473 495])))
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def TPBODY (k : ℕ) : Stmt2 := sq [INC4 k 3, TPBUILD k, LOOK k 4, psb 448 440 402, rld 493 448, pin 448,
  rld 494 448, pcp 449 440, pin 449, rld 495 449, pin 449, rld 496 449, ROTSUB, pin 475]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def EPTP (k : ℕ) : Stmt2 := sq [rcn 470 0, rcn 471 0, rcn 472 0, rcn 473 0, CLR k 3, ps 474 1, ps 538 0,
  .loop 435 538 (sq [pad 474 474 474, pad 474 474 474, pin 538]), pde 474, ps 475 0, .loop 474 475 (TPBODY k)]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def STOREEP : Stmt2 := sq [rst 434 470, pcp 469 434, pin 469, rst 469 471, pin 469, rst 469 472, pin 469,
  rst 469 473]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def EPBODY (k : ℕ) : Stmt2 := sq [RESTR k 1, .ite 433 10 EPONE (.ite 436 10 (EPLOOK k) (EPTP k)), STOREEP,
  INC k 1, pin 433, ps 468 8, psb 434 434 468]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def EPP (k : ℕ) : Stmt2 := sq [POW2, CLR k 1, ps 433 0, pcp 434 404, .loop 432 433 (EPBODY k)]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def SUBCHK (k : ℕ) : Stmt2 := sq [ps 508 1, ps 509 (zb k 1), ps 510 (zb k 2), ps 511 0,
  .loop 431 511 (sq [ild 512 509, ild 513 510, psb 514 513 512, .ite 514 10 skp (ps 508 0), pde 509, pde 510,
    pin 511])]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def VCOMP : Stmt2 := sq [psb 515 434 505, pad 515 515 404,
  pcp 539 505, pin 539, pin 539, pin 539, pin 539, rld 516 539, pin 539, rld 517 539, pin 539, rld 518 539,
  pin 539, rld 519 539,
  pcp 539 515, rld 520 539, pin 539, rld 521 539, pin 539, rld 522 539, pin 539, rld 523 539,
  rmu 524 516 520, rmu 525 517 521, rsu 524 524 525, rmu 525 516 521, rmu 526 517 520, rad 525 525 526,
  rsu 500 500 524, rsu 501 501 525,
  rmu 524 518 522, rmu 525 519 523, rsu 524 524 525, rmu 525 518 523, rmu 526 519 522, rad 525 525 526,
  rsu 502 502 524, rsu 503 503 525]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def VBODY (k : ℕ) : Stmt2 := sq [ps 506 (zb k 2), ild 507 506,
  .ite 507 10 skp (sq [SUBCHK k, .ite 508 10 skp VCOMP]), INC k 2, pin 504, ps 468 8, psb 505 505 468]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def UCOMP (k : ℕ) : Stmt2 := sq [pcp 539 434, rld 500 539, pin 539, rld 501 539, pin 539, rld 502 539, pin 539,
  rld 503 539, CLR k 2, ps 504 0, pcp 505 404, .loop 433 504 (VBODY k),
  pcp 539 434, pin 539, pin 539, pin 539, pin 539, rst 539 500, pin 539, rst 539 501, pin 539, rst 539 502,
  pin 539, rst 539 503]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def UBODY (k : ℕ) : Stmt2 := sq [ps 497 (zb k 1), ild 498 497, .ite 498 10 skp (UCOMP k), INC k 1, pin 433,
  ps 468 8, psb 434 434 468]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def URSP (k : ℕ) : Stmt2 := sq [CLR k 1, ps 433 0, pcp 434 404, .loop 432 433 (UBODY k)]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def FZ : Stmt2 := sq [ps 468 8, pad 527 434 468, pin 527, pin 527, pin 527, pin 527, rld 528 527, pin 527,
  rld 529 527, pin 527, rld 540 527, pin 527, rld 541 527, rsu 530 528 540, rdi 530 530 532, rsu 531 529 541,
  rdi 531 531 532, ps 533 (-2), rld 534 533, rmu 542 530 530, rmu 543 531 531, rad 542 542 543,
  rmu 543 534 534, rsu 542 542 543, .iteR 542 (sq [rcn 530 0, rcn 531 0]) skp,
  psb 535 410 402, pin 535, pin 535, rst 535 530, pin 535, rst 535 531]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def ZZERO : Stmt2 := sq [psb 535 410 402, pin 535, pin 535, rst 535 550, pin 535, rst 535 550]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def P2BODY (k : ℕ) : Stmt2 := sq [IDXT, .ite 430 10 ZZERO (sq [EPP k, URSP k, FZ]), pad 410 410 18, pin 411]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def PASS2 (k : ℕ) : Stmt2 := sq [pcp 410 12, pin 410, ps 411 0, .loop 14 411 (P2BODY k)]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def EQCHK (k : ℕ) : Stmt2 := sq [ps 543 1, rcn 544 1, pcp 545 410, pin 545, pad 545 545 46, pad 546 545 46,
  ps 547 (zb k 2), ps 548 0,
  .loop 431 548 (sq [ild 549 547, .ite 549 10 (sq [rsu 544 550 544, ild 551 545, ild 552 546,
    psb 553 551 552, .ite 553 10 skp (ps 543 0), psb 553 552 551, .ite 553 10 skp (ps 543 0)]) skp,
    pin 545, pin 546, pde 547, pin 548])]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def ADDW : Stmt2 := sq [psb 557 440 402, ps 558 4, pad 557 557 558, rld 559 557, rmu 560 555 541,
  rad 559 559 560, rst 557 559, pin 557, rld 559 557, rmu 560 555 542, rad 559 559 560, rst 557 559]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def WLOOK (k : ℕ) : Stmt2 := sq [LOOK k 0, rad 555 544 550,
  .ite 437 10 skp (sq [psb 556 431 435, .ite 556 10 (rcn 555 2) skp]), ADDW]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def TRANS (k : ℕ) : Stmt2 := sq [ps 561 (zb k 0 - 1 - k), ps 562 (zb k 0 - 1 - 2 * k), ps 563 0,
  .loop 435 563 (sq [ild 564 562, ist 561 564, ist 562 10, pde 561, pde 562, pin 563])]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def WTRANS (k : ℕ) : Stmt2 := .ite 435 10 skp (sq [TRANS k, LOOK k 0, rsu 555 550 544, ADDW])
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def WBODY (k : ℕ) : Stmt2 := sq [EQCHK k, .ite 543 10 skp (sq [RESTR k 2, .ite 436 10 (WLOOK k) (WTRANS k)]),
  INC k 2, pin 433]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def xStep : Stmt2 := sq [ild 582 575, ild 583 576, ild 584 577, pad 585 583 583, pad 585 585 585,
  pad 585 585 584, pad 586 585 47, ild 587 586, pad 588 587 587, pad 588 588 588, pad 588 588 583, ps 589 20,
  pad 588 588 589, ild 590 588, pad 574 574 590, .ite 574 43 skp (psb 574 574 47),
  .ite 587 10 skp (sq [ist 578 582, ist 579 587, ist 580 10, pde 578, pde 579, pde 580, pin 573]),
  pin 575, pin 576, pin 577, pin 581]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def ADDWC : Stmt2 := sq [psb 557 440 402, ps 558 4, pad 557 557 558, rld 559 557, rmu 560 593 541,
  rmu 595 594 542, rsu 560 560 595, rad 559 559 560, rst 557 559, pin 557, rld 559 557, rmu 560 593 542,
  rmu 595 594 541, rad 560 560 595, rad 559 559 560, rst 557 559]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def XCOMP (k : ℕ) : Stmt2 := sq [ps 573 0, ps 574 0, pcp 575 410, pin 575, pad 576 575 46, pad 577 576 46,
  ps 578 (zb k 0 - 1), ps 579 (zb k 0 - 1 - k), ps 580 (zb k 0 - 1 - 2 * k), ps 581 0, .loop 431 581 xStep,
  pcp 591 573, zFill 578 579 580 591, ps 592 (zb k 0), ist 592 573, LOOK k 0,
  .ite 574 10 (sq [rcn 593 1, rcn 594 0]) (.ite 574 11 (sq [rcn 593 0, rcn 594 (-1)])
    (.ite 574 45 (sq [rcn 593 (-1), rcn 594 0]) (sq [rcn 593 0, rcn 594 1]))), ADDWC]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def EXTRA (k : ℕ) : Stmt2 := sq [ps 565 0, ps 566 1, pcp 567 410, pin 567, pad 567 567 46, pad 568 567 46,
  ps 569 0,
  .loop 431 569 (sq [ild 570 567, ild 571 568, .ite 571 10 skp (ps 565 1),
    .ite 570 10 skp (sq [psb 572 570 571, .ite 572 10 (sq [psb 572 571 570, .ite 572 10 (ps 566 0) skp]) skp]),
    pin 567, pin 568, pin 569]),
  .ite 565 10 skp (.ite 566 10 skp (XCOMP k))]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def PCOMP (k : ℕ) : Stmt2 := sq [psb 540 410 402, pin 540, pin 540, rld 541 540, pin 540, rld 542 540,
  POW2, CLR k 2, ps 433 0, .loop 432 433 (WBODY k), EXTRA k]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def P3BODY (k : ℕ) : Stmt2 := sq [IDXT, .ite 430 10 skp (PCOMP k), pad 410 410 18, pin 411]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def PASS3 (k : ℕ) : Stmt2 := sq [pcp 410 12, pin 410, ps 411 0, .loop 14 411 (P3BODY k)]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def P4STORE : Stmt2 := sq [psb 600 410 401, rst 600 607, pin 600, rst 600 608, pad 611 410 18, pde 611, pde 611,
  rst 611 607, pin 611, rst 611 608]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def P4COMP : Stmt2 := sq [psb 600 410 401, rld 601 600, pin 600, rld 602 600, psb 603 410 402, ps 604 4,
  pad 603 603 604, rld 605 603, pin 603, rld 606 603, rsu 607 601 605, rsu 608 602 606, ps 609 (-3),
  rld 610 609, rmu 619 607 607, rmu 620 608 608, rad 619 619 620, rmu 620 610 610, rsu 619 619 620,
  .iteR 619 (sq [rcn 607 0, rcn 608 0]) skp]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def P4BODY : Stmt2 := sq [IDXT, .ite 430 10 (sq [rcn 607 0, rcn 608 0]) P4COMP, P4STORE, pad 410 410 18, pin 411]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def PASS4 : Stmt2 := sq [pcp 410 12, pin 410, ps 411 0, .loop 14 411 P4BODY]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def SETUP : Stmt2 := sq [ps 400 (-2), ild 401 400, pad 402 401 401, pad 403 402 401, psb 404 10 403,
  ps 400 (-3), ild 405 400, pcp 447 18, pde 447, pde 447, ps 533 1, rld 532 533, rcn 550 0]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def CTRL : Stmt2 := sq [ps 612 (-1), ild 613 612, pin 613, ist 612 613, ps 614 1, ild 615 614,
  rcn 618 (1 / 2), ps 616 (-2), rld 617 616, rmu 617 617 618, rst 616 617, ps 616 (-3), rld 617 616,
  rmu 617 617 618, rst 616 617]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def UPD11 (k : ℕ) : Stmt2 := sq [SETUP, PASS1, PASS2 k, PASS3 k, PASS4, CTRL]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def c0K11 (k : ℕ) : ℝ := LindbladStructLearn.Urs.c0K k
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def C1K11 (k : ℕ) : ℝ := LindbladStructLearn.Urs.C1K k
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def PRE11a : Stmt2 := sq [ps 300 0, rld 300 300, pin 300, rld 301 300, pin 300, rld 312 300, rsu 303 300 301,
  ps 319 1, ild 320 319]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def ptrR (d a : ℕ) : Stmt2 := .ins (.pointerReal d a)
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def dbl11 : Stmt2 := sq [rsu 305 300 306, .iteR 305 (ps 311 0) (sq [rad 306 306 306, rmu 322 322 323, pin 310])]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def PRE11b (k : ℕ) : Stmt2 := sq [ps 310 0, ps 311 1, rcn 307 0, rad 306 301 307, rcn 322 1, rcn 323 (1 / 2),
  .loop 311 10 dbl11, rcn 308 (c0K11 k), rdi 309 308 300, ptrR 321 320, rdi 324 300 321, rmu 324 324 322,
  rcn 325 (1 / (C1K11 k * c0K11 k)), rmu 324 324 325,
  ps 300 1, rst 300 309, ps 300 2, rst 300 324, ps 300 3, rst 300 312, ps 300 1, ist 300 310]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def tFill : Stmt2 := sq [ist 431 429, pad 429 429 423, pde 431, pin 430]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def TBODY (k : ℕ) : Stmt2 := sq [ps 428 (3 * k), psb 428 428 425, ps 427 4, .ite 428 46 (pcp 427 0) skp,
  .ite 428 10 (sq [pcp 427 46, pin 427]) skp, ps 429 0, ps 430 0, pcp 431 420, pcp 432 427, pin 432,
  .loop 432 430 tFill, psb 423 429 423, pad 420 420 404, pin 425]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def TABS (k : ℕ) : Stmt2 := sq [ps 420 (zb k 5), ps 421 0, ps 422 (3 * k),
  .loop 422 421 (sq [psb 420 420 404, pin 421]), pcp 423 18, ps 425 0, ps 426 (3 * k + 1), .loop 426 425 (TBODY k)]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def I0BODY : Stmt2 := sq [psb 600 410 401, rst 600 550, pin 600, rst 600 550, pad 611 410 18, pde 611, pde 611,
  rst 611 550, pin 611, rst 611 550, pad 410 410 18, pin 411]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def INIT11 (k : ℕ) : Stmt2 := sq [rcn 550 0,
  pcp 401 12, pin 401, ps 402 0, .loop 14 402 (sq [pad 401 401 18, pin 402]), ps 403 100, pad 401 401 403,
  ps 400 (-2), ist 400 401,
  pcp 404 0, pad 404 404 46, ps 405 6, pad 404 404 405, ps 400 (-3), ist 400 404,
  TABS k,
  pcp 410 12, pin 410, ps 411 0, .loop 14 411 I0BODY,
  ps 400 (-1), ps 406 0, ist 400 406,
  ps 407 2, rld 610 407, rcn 611 (C1K11 k * c0K11 k), rmu 610 610 611, ps 407 1, ild 408 407, rcn 612 1,
  ps 409 0, .loop 408 409 (sq [rad 612 612 612, pin 409]), rmu 610 610 612,
  rcn 613 (1 / (800 * 16 ^ k)), rmu 614 610 613, ps 407 (-2), rst 407 614,
  rcn 613 (1 / 4), rmu 614 610 613, ps 407 (-3), rst 407 614]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def aT11 (k : ℕ) : ℕ := (prog55 k).length
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def aZ11 (k : ℕ) : ℕ := aT11 k + PRE11a.len + 2 + (PRE11b k).len + 1
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def aI11 (k : ℕ) : ℕ := aZ11 k + 2
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def aU11 (k : ℕ) : ℕ := aI11 k + (INIT11 k).len + 1
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def aF11 (k : ℕ) : ℕ := aU11 k + (UPD11 k).len + 2
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def tail11 (k : ℕ) : List Instr :=
  PRE11a.comp (aT11 k) ++ [.core (.jle 303 (aZ11 k)), .core (.pjle 320 10 (aZ11 k))] ++
  (PRE11b k).comp (aT11 k + PRE11a.len + 2) ++ [.core (.pjle 0 0 (aPRE k))] ++
  [.core (.pset 305 2), .halt 305] ++
  (INIT11 k).comp (aI11 k) ++ [.core (.pjle 0 0 aR)] ++
  (UPD11 k).comp (aU11 k) ++ [.core (.pjle 615 613 (aF11 k)), .core (.pjle 0 0 aR), .halt 12]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def prog11 (k : ℕ) : Program :=
  ((((prog55 k).set 0 (.core (.pjle 0 0 (aT11 k)))).set aH (.core (.pjle 0 0 (aI11 k)))).set (aJ k)
    (.core (.pjle 0 0 (aU11 k)))) ++ tail11 k
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def paux1_11 (k : ℕ) : Program := (prog11 k).set aH (.halt 12)
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def paux2_11 (k : ℕ) : Program := (prog11 k).set (aJ k) (.halt 12)
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def bit (u r : ℕ) : ℕ := u / 2 ^ r % 2
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def f4 (a : ℕ) : Fin 4 := ⟨a % 4, Nat.mod_lt _ (by norm_num)⟩
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def lmN (a b : ℕ) : ℕ := (letterMul (f4 a) (f4 b) : ℕ)
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def phN (a b : ℕ) : ℕ := LindbladStructLearn.Mach.A1.phexp (f4 a) (f4 b)
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def keepL (D : ℕ → ℕ) (keep : ℕ → Bool) : List ℕ := (List.range (D 0)).filter keep
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def compD (k : ℕ) (D : ℕ → ℕ) (keep : ℕ → Bool) (f1 f2 : ℕ → ℕ) : ℕ → ℕ := fun i =>
  let L := keepL D keep
  if i = 0 then L.length
  else if i ≤ k then L.getD (i - 1) 0 |> fun r => if i - 1 < L.length then D (1 + r) else 0
  else if i ≤ 2 * k then L.getD (i - 1 - k) 0 |> fun r => if i - 1 - k < L.length then f1 r else 0
  else if i ≤ 3 * k then L.getD (i - 1 - 2 * k) 0 |> fun r => if i - 1 - 2 * k < L.length then f2 r else 0
  else 0
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def restrD (k : ℕ) (D : ℕ → ℕ) (u : ℕ) : ℕ → ℕ :=
  compD k D (fun r => bit u r == 1) (fun r => D (1 + k + r)) (fun r => D (1 + 2 * k + r))
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def l1Z (k : ℕ) (R : ℕ → ℕ) : Bool := (List.range (R 0)).all fun r => R (1 + k + r) == 0
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def l2Z (k : ℕ) (R : ℕ → ℕ) : Bool := (List.range (R 0)).all fun r => R (1 + 2 * k + r) == 0
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def tpD (k : ℕ) (R : ℕ → ℕ) (c : ℕ) : ℕ → ℕ := fun i =>
  if i = 0 then R 0
  else if i ≤ k then R i
  else if i ≤ 2 * k then (if i - 1 - k < R 0 then c / 4 ^ (i - 1 - k) % 4 else 0)
  else if i ≤ 3 * k then (if i - 1 - 2 * k < R 0 then lmN (c / 4 ^ (i - 1 - 2 * k) % 4) (R i) else 0)
  else 0
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def tpE (k : ℕ) (R : ℕ → ℕ) (c : ℕ) : ℕ := ∑ r ∈ Finset.range (R 0), phN (c / 4 ^ r % 4) (R (1 + 2 * k + r))
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def oN (k n : ℕ) (D : ℕ → ℕ) : ℕ := Rec.oval k n (3 * k) D
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def EPm (k n : ℕ) (e : ℕ → ℂ) (D : ℕ → ℕ) (u : ℕ) : ℂ :=
  if u = 0 then 1 else
  if l1Z k (restrD k D u) then
    - ∑ c ∈ Finset.Ico 1 (4 ^ (restrD k D u 0)),
        Complex.I ^ tpE k (restrD k D u) c * e (oN k n (tpD k (restrD k D u) c))
  else e (oN k n (restrD k D u))
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def KUm (s : ℕ) (E : ℕ → ℂ) : ℕ → ℂ
  | u => if bit u 0 = 1 then
      E u - ∑ v ∈ (Finset.range u).attach.filter (fun v => bit v.1 0 = 1 ∧ ∀ r < s, bit v.1 r ≤ bit u r),
        KUm s E v.1 * E (u - v.1)
    else 0
termination_by u => u
decreasing_by exact Finset.mem_range.1 v.2
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def isIdxD (k : ℕ) (D : ℕ → ℕ) : Prop := Rec.validD k D ∧ D 0 ≤ k ∧ ∃ r < D 0, D (1 + k + r) ≠ 0
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open Classical in
def Zspec (k n : ℕ) (t τ : ℝ) (ex el : ℕ → ℂ) (D : ℕ → ℕ) : ℂ :=
  if isIdxD k D then
    roundVec τ (fun _ : Unit => (KUm (D 0) (EPm k n ex D) (2 ^ D 0 - 1) -
      KUm (D 0) (EPm k n el D) (2 ^ D 0 - 1)) / (t : ℂ)) ()
  else 0
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def eqOut (k : ℕ) (D : ℕ → ℕ) (w : ℕ) : Bool :=
  (List.range (D 0)).all fun r => bit w r == 1 || D (1 + k + r) == D (1 + 2 * k + r)
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def pushW (k n : ℕ) (D : ℕ → ℕ) (w : ℕ) : List (ℕ × ℂ) :=
  let R := restrD k D w
  let sg : ℂ := (-1) ^ (D 0 - R 0)
  if !eqOut k D w then []
  else if !l1Z k R then [(oN k n R, if l2Z k R && R 0 == D 0 then 2 else sg)]
  else if R 0 = 0 then []
  else [(oN k n (compD k D (fun r => bit w r == 1) (fun r => D (1 + 2 * k + r)) (fun _ => 0)), -sg)]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def pushX (k n : ℕ) (D : ℕ → ℕ) : List (ℕ × ℂ) :=
  let m : ℕ → ℕ := fun r => lmN (D (1 + k + r)) (D (1 + 2 * k + r))
  if (List.range (D 0)).any (fun r => D (1 + 2 * k + r) != 0) &&
      (List.range (D 0)).all (fun r => D (1 + k + r) == 0 || D (1 + k + r) != D (1 + 2 * k + r)) then
    [(oN k n (compD k D (fun r => m r != 0) m (fun _ => 0)),
      star (Complex.I ^ (∑ r ∈ Finset.range (D 0), phN (m r) (D (1 + k + r)))))]
  else []
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def pushAll (k n : ℕ) (D : ℕ → ℕ) : List (ℕ × ℂ) :=
  ((List.range (2 ^ D 0)).flatMap (pushW k n D)) ++ pushX k n D
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open Classical in
def Wspec (k n : ℕ) (Z : ℕ → ℂ) (j' : ℕ) : ℂ :=
  ∑ b ∈ Finset.range (Rec.Kc k n), if isIdxD k (Rec.Dseq k n b) then
    ((pushAll k n (Rec.Dseq k n b)).map fun pc => if pc.1 = j' then pc.2 * Z b else 0).sum else 0
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
def Dn (k n : ℕ) (p : ℤ) : ℤ := recA k p (Kc k n) + 100
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
def wt (k n i : ℕ) : ℕ := ∏ i' ∈ Finset.Ioc i (3 * k), Rec.rad k n i'
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
def TabsOK (k n : ℕ) (im : ℤ → ℤ) : Prop :=
  ∀ i : ℕ, i ≤ 3 * k → ∀ v : ℕ, v ≤ Rec.rad k n i →
    im (zb k 5 - (i : ℤ) * ((n : ℤ) + k + 6) - (v : ℤ)) = ((v * wt k n i * (3 * k + 3) : ℕ) : ℤ)
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
def bkC (k n : ℕ) (p : ℤ) (j : ℕ) : ℤ := recA k p j - Dn k n p
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
def scC (k n : ℕ) (p : ℤ) (j : ℕ) : ℤ := recA k p j - 2 * Dn k n p
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
def mbC (k n : ℕ) (p : ℤ) (u : ℕ) : ℤ := -3 * Dn k n p - 8 * u
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
def rdC (s : MState) (w : ℤ) : ℂ := ⟨s.core.mem w, s.core.mem (w + 1)⟩
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
def exOf (k n : ℕ) (p : ℤ) (s : MState) (j : ℕ) : ℂ := rdC s (scC k n p j)
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
def elOf (k : ℕ) (p : ℤ) (s : MState) (j : ℕ) : ℂ := rdC s (recA k p j + 1)
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
def InZones (k : ℕ) (w : ℤ) : Prop := zb k 5 < w ∧ w ≤ -10
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
def posSet (k n : ℕ) (D : ℕ → ℕ) (u : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i => ∃ r < D 0, bit u r = 1 ∧ D (1 + r) = (i : ℕ)
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
structure UCtx (k n : ℕ) (p : ℤ) (t : ℝ) (s : MState) : Prop where
  p0 : s.core.ptrs 0 = n
  p10 : s.core.ptrs 10 = 0
  p11 : s.core.ptrs 11 = 1
  p12 : s.core.ptrs 12 = p
  p14 : s.core.ptrs 14 = Kc k n
  p18 : s.core.ptrs 18 = 3 * k + 3
  p43 : s.core.ptrs 43 = 3
  p45 : s.core.ptrs 45 = 2
  p46 : s.core.ptrs 46 = k
  p47 : s.core.ptrs 47 = 4
  p401 : s.core.ptrs 401 = Dn k n p
  p402 : s.core.ptrs 402 = 2 * Dn k n p
  p404 : s.core.ptrs 404 = -3 * Dn k n p
  p405 : s.core.ptrs 405 = n + k + 6
  p447 : s.core.ptrs 447 = 3 * k + 1
  r532 : s.core.regs 532 = t
  r550 : s.core.regs 550 = 0
  tab : A1.Tab s.intMem
  recs : RecMem n k s.intMem p
  tabs : TabsOK k n s.intMem
  hp : 36 ≤ p
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
open Classical in
def xNew (k n : ℕ) (t τ ρ : ℝ) (R : MState) (p : ℤ) (jr : ℕ) : ℂ :=
  let ex : ℕ → ℂ := fun b => (t : ℂ) * rdC R (recA k p b + 3 * k + 1) + elOf k p R b
  let Z : ℕ → ℂ := fun b => Zspec k n t τ ex (elOf k p R) (Dseq k n b)
  if isIdxD k (Dseq k n jr) then roundVec ρ (fun _ : Unit => rdC R (bkC k n p jr) - Wspec k n Z jr) () else 0
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
def cEP (k : ℕ) : ℕ := 10000 * (k + 1) ^ 2 * 8 ^ (k + 1)
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
def cP2 (k : ℕ) : ℕ := 30000 * (k + 1) ^ 2 * 8 ^ (k + 1)
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
def cP3 (k : ℕ) : ℕ := 10000 * (k + 1) ^ 2 * 8 ^ (k + 1)
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
def updCost11 (k K : ℕ) : ℕ := 100000 * (k + 1) ^ 2 * 8 ^ (k + 1) * (K + 1)
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
def initCost11 (k n K T : ℕ) : ℕ := 1000 * (k + 1) * (n + k + 10) + 100 * K + 10 * T + 200
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
def T11 (g ε : ℝ) : ℕ := ⌈Real.logb 2 (g / ε)⌉₊
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
def eta11 (k : ℕ) (g ε : ℝ) (d : ℕ) : ℝ := g / d * (1 / 2) ^ T11 g ε * (1 / (C1K11 k * c0K11 k))
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable {R : ℕ → ℕ} (hn : 1 ≤ n) (hR : InRange k n R) (hv : validD k R) (hz : (pairOf n k R).1 = 0)
include hn hR hv hz
def tpA (k n : ℕ) (R : ℕ → ℕ) (c : ℕ) : Pauli n := (pairOf n k (tpD k R c)).1
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable {R : ℕ → ℕ} (hn : 1 ≤ n) (hR : InRange k n R) (hv : validD k R) (hz : (pairOf n k R).1 = 0)
include hn hR hv hz
def tpd (n : ℕ) (R : ℕ → ℕ) (A : Pauli n) (r : ℕ) : ℕ :=
  if h : R (1 + r) < n then ((A ⟨R (1 + r), h⟩ : Fin 4) : ℕ) else 0
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable {R : ℕ → ℕ} (hn : 1 ≤ n) (hR : InRange k n R) (hv : validD k R) (hz : (pairOf n k R).1 = 0)
include hn hR hv hz
def tpG (n : ℕ) (R : ℕ → ℕ) (A : Pauli n) : ℕ := ∑ r ∈ Finset.range (R 0), tpd n R A r * 4 ^ r
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable {D : ℕ → ℕ} (hD : InRange k n D) (hv : validD k D)
include hD hv
def dV (n : ℕ) (D : ℕ → ℕ) (V : Finset (Fin n)) (r : ℕ) : ℕ :=
  if h : D (1 + r) < n then (if (⟨D (1 + r), h⟩ : Fin n) ∈ V then 1 else 0) else 0
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
variable {D : ℕ → ℕ} (hD : InRange k n D) (hv : validD k D)
include hD hv
def maskOf (n : ℕ) (D : ℕ → ℕ) (V : Finset (Fin n)) : ℕ :=
  ∑ r ∈ Finset.range (D 0), dV n D V r * 2 ^ r
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
def sgW (Q : Pauli n × Pauli n) (W : Finset (Fin n)) : ℂ := (-1) ^ ((pairSupport Q).card - W.card)
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
open Classical in
def cW (Q P : Pauli n × Pauli n) (W : Finset (Fin n)) : ℂ :=
  if ∀ i ∉ W, Q.1 i = Q.2 i then
    if (Urs.rpair W Q).1 ≠ 0 then
      (if Urs.rpair W Q = P then
        (if (Urs.rpair W Q).2 = 0 ∧ W.card = (pairSupport Q).card then 2 else sgW Q W) else 0)
    else if W = ∅ then 0 else (if (restrict W Q.2, (0 : Pauli n)) = P then -sgW Q W else 0)
  else 0
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Rec
variable {k n : ℕ}
open Classical in
def cX (Q P : Pauli n × Pauli n) : ℂ :=
  if Q.2 ≠ 0 ∧ (∀ i, Q.1 i ≠ 0 → Q.1 i ≠ Q.2 i) ∧ (pauliProd Q.1 Q.2, (0 : Pauli n)) = P then
    star (pauliPhase (pauliProd Q.1 Q.2) Q.1) else 0
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
variable {n k : ℕ}
lemma isIdx_pair (hn : 1 ≤ n) (j : ℕ) (h : isIdxD k (Dseq k n j)) :
    (pairOf n k (Dseq k n j)).1 ≠ 0 ∧ (pairSupport (pairOf n k (Dseq k n j))).card ≤ k := by
  have hD := Dseq_inRange k n hn j
  obtain ⟨hv, hs, r, hr, hl⟩ := h
  refine ⟨fun h0 => ?_, by rw [D6L.card_pairOf hD hv]; exact hs⟩
  have hsite : Dseq k n j (1 + r) < n := D6L.site_lt hD r (by omega)
  have := (pairOf_site hD hv r hr ⟨_, hsite⟩ rfl).1
  rw [h0] at this
  have h1 := congrArg Fin.val this
  simp only [Pi.zero_apply, Fin.val_zero, L1] at h1
  rw [Nat.mod_eq_of_lt (l1_lt hD r (by omega))] at h1
  exact hl h1.symm
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
variable {n k : ℕ}
def idxOf (hn : 1 ≤ n) (j : ℕ) (h : isIdxD k (Dseq k n j)) : Idx n k :=
  ⟨pairOf n k (Dseq k n j), isIdx_pair hn j h⟩
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
def dig (B x r : ℕ) : ℕ := x / B ^ r % B
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
def Lp (u r : ℕ) : List ℕ := (List.range r).filter (fun r => bit u r == 1)
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
def RC (t u : MState) : Prop :=
  u.intMem = Function.update (Function.update (Function.update t.intMem (t.core.ptrs 456)
      (t.intMem (t.core.ptrs 453))) (t.core.ptrs 457) (t.intMem (t.core.ptrs 454))) (t.core.ptrs 458)
      (t.intMem (t.core.ptrs 455)) ∧
  u.core.ptrs 435 = t.core.ptrs 435 + 1 ∧
  u.core.ptrs 436 = (if t.intMem (t.core.ptrs 454) ≤ 0 then t.core.ptrs 436 else 0) ∧
  u.core.ptrs 437 = (if t.intMem (t.core.ptrs 455) ≤ 0 then t.core.ptrs 437 else 0) ∧
  u.core.ptrs 456 = t.core.ptrs 456 - 1 ∧ u.core.ptrs 457 = t.core.ptrs 457 - 1 ∧
  u.core.ptrs 458 = t.core.ptrs 458 - 1 ∧
  (∀ q, q ≠ 435 → q ≠ 436 → q ≠ 437 → q ≠ 456 → q ≠ 457 → q ≠ 458 → q ≠ 462 →
    u.core.ptrs q = t.core.ptrs q) ∧
  u.core.mem = t.core.mem ∧ u.core.regs = t.core.regs
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
def RInv (k z : ℕ) (D : ℕ → ℕ) (u : ℕ) (A : ℤ) (s : MState) (r : ℕ) (t : MState) : Prop :=
  t.core.ptrs 435 = ((Lp u r).length : ℤ) ∧
  t.core.ptrs 436 = (if ∀ x ∈ Lp u r, D (1 + k + x) = 0 then 1 else 0) ∧
  t.core.ptrs 437 = (if ∀ x ∈ Lp u r, D (1 + 2 * k + x) = 0 then 1 else 0) ∧
  t.core.ptrs 453 = A + 1 + r ∧ t.core.ptrs 454 = A + 1 + k + r ∧ t.core.ptrs 455 = A + 1 + 2 * k + r ∧
  t.core.ptrs 456 = zb k 0 - 1 - (Lp u r).length ∧
  t.core.ptrs 457 = zb k 0 - 1 - k - (Lp u r).length ∧
  t.core.ptrs 458 = zb k 0 - 1 - 2 * k - (Lp u r).length ∧
  t.core.ptrs 459 = zb k z - r ∧ t.core.ptrs 460 = r ∧
  (∀ q, (q < 435 ∨ (437 < q ∧ q < 453) ∨ 462 < q) → t.core.ptrs q = s.core.ptrs q) ∧
  (∀ m < (Lp u r).length, t.intMem (zb k 0 - 1 - m) = D (1 + (Lp u r).getD m 0) ∧
    t.intMem (zb k 0 - 1 - k - m) = D (1 + k + (Lp u r).getD m 0) ∧
    t.intMem (zb k 0 - 1 - 2 * k - m) = D (1 + 2 * k + (Lp u r).getD m 0)) ∧
  (∀ w, (∀ m < (Lp u r).length, w ≠ zb k 0 - 1 - m ∧ w ≠ zb k 0 - 1 - k - m ∧
    w ≠ zb k 0 - 1 - 2 * k - m) → t.intMem w = s.intMem w) ∧
  t.core.mem = s.core.mem ∧ t.core.regs = s.core.regs
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
def NotMb (k n : ℕ) (p : ℤ) (w : ℤ) : Prop := ∀ u < 2 ^ k, ∀ i < 8, w ≠ mbC k n p u + i
end LindbladStructLearn.Mach.M11.PB

namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
def Kp (q : ℕ) : Prop := q < 400 ∨ q = 401 ∨ q = 402 ∨ q = 404 ∨ q = 405 ∨ q = 447 ∨ q = 410 ∨ q = 411 ∨ q = 431
end LindbladStructLearn.Mach.M11.PB

namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
def Kr (q : ℕ) : Prop := q < 400 ∨ q = 532 ∨ q = 550
end LindbladStructLearn.Mach.M11.PB

namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
structure EF (k n : ℕ) (p : ℤ) (s0 s : MState) : Prop where
  ptrs : ∀ q, Kp q → s.core.ptrs q = s0.core.ptrs q
  regs : ∀ q, Kr q → s.core.regs q = s0.core.regs q
  int : ∀ w, ¬ InZones k w → s.intMem w = s0.intMem w
  mem : ∀ w, NotMb k n p w → s.core.mem w = s0.core.mem w
end LindbladStructLearn.Mach.M11.PB

namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
def tpPre : List Stmt2 := [ild 485 478, ist 481 485, ild 486 480, ist 482 486, ild 487 479, pad 488 486 486,
  pad 488 488 488, pad 488 488 487, pad 489 488 47, ild 490 489, ist 483 490, ps 491 20, pad 489 488 491,
  ild 490 489, pad 476 476 490]
end LindbladStructLearn.Mach.M11.PB

namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
def tpPost : List Stmt2 := [pde 478, pde 479, pde 480, pde 481, pde 482, pde 483, pin 484]
end LindbladStructLearn.Mach.M11.PB

namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
def TPinv (k : ℕ) (s : MState) (R : ℕ → ℕ) (c J : ℕ) (t : MState) : Prop :=
  (∀ q, q < 476 ∨ 492 < q → t.core.ptrs q = s.core.ptrs q) ∧ t.core.mem = s.core.mem ∧
  t.core.regs = s.core.regs ∧ t.intMem (zb k 4) = R 0 ∧
  (∀ r < J, t.intMem (zb k 4 - 1 - r) = ((if r < R 0 then R (1 + r) else 0 : ℕ) : ℤ) ∧
    t.intMem (zb k 4 - 1 - k - r) = ((if r < R 0 then c / 4 ^ r % 4 else 0 : ℕ) : ℤ) ∧
    t.intMem (zb k 4 - 1 - 2 * k - r) =
      ((if r < R 0 then lmN (c / 4 ^ r % 4) (R (1 + 2 * k + r)) else 0 : ℕ) : ℤ)) ∧
  (∀ w, (∀ i : ℕ, i ≤ 3 * k → w ≠ zb k 4 - i) → t.intMem w = s.intMem w) ∧
  t.core.ptrs 481 = zb k 4 - 1 - J ∧ t.core.ptrs 482 = zb k 4 - 1 - k - J ∧
  t.core.ptrs 483 = zb k 4 - 1 - 2 * k - J
end LindbladStructLearn.Mach.M11.PB

namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
def tpS (k : ℕ) (R : ℕ → ℕ) (c j : ℕ) : ℕ := ∑ r ∈ Finset.range j, phN (c / 4 ^ r % 4) (R (1 + 2 * k + r))
end LindbladStructLearn.Mach.M11.PB

namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
def TPinv1 (k : ℕ) (s : MState) (R : ℕ → ℕ) (c j : ℕ) (t : MState) : Prop :=
  TPinv k s R c j t ∧ t.core.ptrs 484 = j ∧ t.core.ptrs 478 = zb k 0 - 1 - j ∧
  t.core.ptrs 479 = zb k 0 - 1 - 2 * k - j ∧ t.core.ptrs 480 = zb k 3 - j ∧
  t.core.ptrs 476 = ((tpS k R c j % 4 : ℕ) : ℤ)
end LindbladStructLearn.Mach.M11.PB

namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
def TPinv2 (k : ℕ) (s : MState) (R : ℕ → ℕ) (c j : ℕ) (t : MState) : Prop :=
  TPinv k s R c (R 0 + j) t ∧ t.core.ptrs 492 = (R 0 + j : ℕ) ∧ t.core.ptrs 476 = ((tpS k R c (R 0) % 4 : ℕ) : ℤ)
end LindbladStructLearn.Mach.M11.PB

namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
def ldL (a b c d : ℕ) : List Stmt2 :=
  [psb 448 440 402, rld a 448, pin 448, rld b 448, pcp 449 440, pin 449, rld c 449, pin 449, rld d 449]
end LindbladStructLearn.Mach.M11.PB

namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
def TBtail : Stmt2 := sq (ldL 493 494 495 496 ++ [ROTSUB, pin 475])
end LindbladStructLearn.Mach.M11.PB

namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
def pw4 : Stmt2 := sq [pad 474 474 474, pad 474 474 474, pin 538]
end LindbladStructLearn.Mach.M11.PB

namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
def EPinv (k n : ℕ) (p : ℤ) (t : MState) (R : ℕ → ℕ) (c : ℕ) (u : MState) : Prop :=
  u.core.ptrs 475 = c ∧ u.core.ptrs 474 = ((4 ^ R 0 - 1 : ℕ) : ℤ) ∧
  (∀ r ≤ k, u.intMem (zb k 3 - r) = (c / 4 ^ r % 4 : ℕ)) ∧
  (∀ w, (∀ r : ℕ, r ≤ k → w ≠ zb k 3 - r) → (∀ i : ℕ, i ≤ 3 * k → w ≠ zb k 4 - i) →
    u.intMem w = t.intMem w) ∧ u.core.mem = t.core.mem ∧
  (∀ q, q < 470 ∨ (473 < q ∧ q < 493) ∨ 496 < q → u.core.regs q = t.core.regs q) ∧
  (∀ q, q < 440 ∨ q = 447 ∨ (452 < q ∧ q < 474) ∨ (496 < q ∧ q ≠ 538) → u.core.ptrs q = t.core.ptrs q) ∧
  (⟨u.core.regs 470, u.core.regs 471⟩ : ℂ) =
    - ∑ c' ∈ Finset.Ico 1 (c + 1), Complex.I ^ tpE k R c' * rdC t (scC k n p (oN k n (tpD k R c'))) ∧
  (⟨u.core.regs 472, u.core.regs 473⟩ : ℂ) =
    - ∑ c' ∈ Finset.Ico 1 (c + 1), Complex.I ^ tpE k R c' * rdC t (recA k p (oN k n (tpD k R c')) + 1)
end LindbladStructLearn.Mach.M11.PB

namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
def EPIq (k n : ℕ) (p : ℤ) (t : MState) (D : ℕ → ℕ) (u : ℕ) (t2 : MState) : Prop :=
  (∀ w, (∀ r : ℕ, r ≤ k → w ≠ zb k 3 - r) → (∀ i : ℕ, i ≤ 3 * k → w ≠ zb k 4 - i) →
    t2.intMem w = t.intMem w) ∧ t2.core.mem = t.core.mem ∧
  (∀ q, q < 470 ∨ (473 < q ∧ q < 493) ∨ 496 < q → t2.core.regs q = t.core.regs q) ∧
  (∀ q, q < 440 ∨ q = 447 → t2.core.ptrs q = t.core.ptrs q) ∧
  (⟨t2.core.regs 470, t2.core.regs 471⟩ : ℂ) = EPm k n (exOf k n p t) D u ∧
  (⟨t2.core.regs 472, t2.core.regs 473⟩ : ℂ) = EPm k n (elOf k p t) D u
end LindbladStructLearn.Mach.M11.PB

namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
def cIT (k : ℕ) : ℕ := 4 ^ k * (80 * k + 102) + 30 * k + 60
end LindbladStructLearn.Mach.M11.PB

namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
def tl3 : Stmt2 := sq [pin 433, ps 468 8, psb 434 434 468]
end LindbladStructLearn.Mach.M11.PB

namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
def EPPinv (k n : ℕ) (p : ℤ) (s0 : MState) (D : ℕ → ℕ) (u : ℕ) (t : MState) : Prop :=
  EF k n p s0 t ∧ t.core.ptrs 432 = ((2 ^ D 0 : ℕ) : ℤ) ∧ t.core.ptrs 433 = u ∧
  t.core.ptrs 434 = mbC k n p u ∧ (∀ r ≤ k, t.intMem (zb k 1 - r) = bit u r) ∧
  ∀ v < u, rdC t (mbC k n p v) = EPm k n (exOf k n p s0) D v ∧
    rdC t (mbC k n p v + 2) = EPm k n (elOf k p s0) D v
end LindbladStructLearn.Mach.M11.PB

namespace LindbladStructLearn.Mach.M11.PB
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
def cBD (k : ℕ) : ℕ := 4 ^ k * (80 * k + 102) + 70 * k + 140
end LindbladStructLearn.Mach.M11.PB

namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
def subBody : Stmt2 := sq [ild 512 509, ild 513 510, psb 514 513 512, .ite 514 10 skp (ps 508 0), pde 509, pde 510,
  pin 511]
end LindbladStructLearn.Mach.M11.PC

namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
def rC (y : MState) (q : ℕ) : ℂ := ⟨y.core.regs q, y.core.regs (q + 1)⟩
end LindbladStructLearn.Mach.M11.PC

namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
def mbA (M0 : ℤ) (w : ℕ) : ℤ := M0 - 8 * (w : ℤ)
end LindbladStructLearn.Mach.M11.PC

namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
def VF (q : ℕ) : Prop := q ≠ 450 ∧ q ≠ 451 ∧ q ≠ 452 ∧ q ≠ 468 ∧ (q < 504 ∨ 515 < q) ∧ q ≠ 539
end LindbladStructLearn.Mach.M11.PC

namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
structure VI (k sz u : ℕ) (M0 : ℤ) (E1 E2 K1 K2 : ℕ → ℂ) (y0 : MState) (v : ℕ) (y : MState) : Prop where
  p504 : y.core.ptrs 504 = v
  p505 : y.core.ptrs 505 = M0 - 8 * (v : ℤ)
  z1 : ∀ r ≤ k, y.intMem (zb k 1 - r) = bit u r
  z2 : ∀ r ≤ k, y.intMem (zb k 2 - r) = bit v r
  int : ∀ w, (∀ r ≤ k, w ≠ zb k 2 - r) → y.intMem w = y0.intMem w
  mem : y.core.mem = y0.core.mem
  ptrs : ∀ q, VF q → y.core.ptrs q = y0.core.ptrs q
  regs : ∀ q, (q < 500 ∨ 526 < q) → y.core.regs q = y0.core.regs q
  a1 : rC y 500 = rC y0 500 - ∑ v' ∈ Finset.range v,
    (if bit v' 0 = 1 ∧ ∀ r < sz, bit v' r ≤ bit u r then K1 v' * E1 (u - v') else 0)
  a2 : rC y 502 = rC y0 502 - ∑ v' ∈ Finset.range v,
    (if bit v' 0 = 1 ∧ ∀ r < sz, bit v' r ≤ bit u r then K2 v' * E2 (u - v') else 0)
end LindbladStructLearn.Mach.M11.PC

namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
def UTAIL : Stmt2 := sq [pcp 539 434, pin 539, pin 539, pin 539, pin 539, rst 539 500, pin 539, rst 539 501,
  pin 539, rst 539 502, pin 539, rst 539 503]
end LindbladStructLearn.Mach.M11.PC

namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
def UF (q : ℕ) : Prop := VF q ∧ q ≠ 433 ∧ q ≠ 434 ∧ q ≠ 497 ∧ q ≠ 498
end LindbladStructLearn.Mach.M11.PC

namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
structure UI (k sz : ℕ) (M0 : ℤ) (E1 E2 : ℕ → ℂ) (x0 : MState) (u : ℕ) (x : MState) : Prop where
  p433 : x.core.ptrs 433 = u
  p434 : x.core.ptrs 434 = M0 - 8 * (u : ℤ)
  z1 : ∀ r ≤ k, x.intMem (zb k 1 - r) = bit u r
  int : ∀ w, (∀ r ≤ k, w ≠ zb k 1 - r) → (∀ r ≤ k, w ≠ zb k 2 - r) → x.intMem w = x0.intMem w
  kv : ∀ v < u, bit v 0 = 1 →
    rdC x (M0 - 8 * (v : ℤ) + 4) = KUm sz E1 v ∧ rdC x (M0 - 8 * (v : ℤ) + 6) = KUm sz E2 v
  mem : ∀ w, (∀ v < u, ∀ i : ℕ, 4 ≤ i → i < 8 → w ≠ M0 - 8 * (v : ℤ) + i) → x.core.mem w = x0.core.mem w
  ptrs : ∀ q, UF q → x.core.ptrs q = x0.core.ptrs q
  regs : ∀ q, (q < 500 ∨ 526 < q) → x.core.regs q = x0.core.regs q
end LindbladStructLearn.Mach.M11.PC

namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
def cU (k : ℕ) : ℕ := 2 ^ k * (25 * k + 97) + 5 * k + 40
end LindbladStructLearn.Mach.M11.PC

namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
def cUB (k : ℕ) : ℕ := cU k + 10 * k + 30
end LindbladStructLearn.Mach.M11.PC

namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
def cURSP (k : ℕ) : ℕ := 2 ^ k * (cUB k + 2) + 5 * k + 15
end LindbladStructLearn.Mach.M11.PC

namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
def Wr (k n : ℕ) (p : ℤ) (j : ℕ) (w : ℤ) : Prop :=
  (∃ j' < j, w = scC k n p j' + 2 ∨ w = scC k n p j' + 3) ∨ (∃ u < 2 ^ k, ∃ i < 8, w = mbC k n p u + i)
end LindbladStructLearn.Mach.M11.PC

namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
def KP (q : ℕ) : Prop := q < 400 ∨ q = 401 ∨ q = 402 ∨ q = 404 ∨ q = 405 ∨ q = 447
end LindbladStructLearn.Mach.M11.PC

namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
def KR (q : ℕ) : Prop := q < 400 ∨ q = 532 ∨ q = 550
end LindbladStructLearn.Mach.M11.PC

namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
structure MR (k n : ℕ) (p : ℤ) (t τ : ℝ) (ex el : ℕ → ℂ) (j : ℕ) (y y3 : MState) : Prop where
  U : UCtx k n p t y3
  p410 : y3.core.ptrs 410 = y.core.ptrs 410
  p411 : y3.core.ptrs 411 = y.core.ptrs 411
  z : rdC y3 (scC k n p j + 2) = Zspec k n t τ ex el (Dseq k n j)
  mem : ∀ w, w ≠ scC k n p j + 2 → w ≠ scC k n p j + 3 → (∀ u < 2 ^ k, ∀ i < 8, w ≠ mbC k n p u + i) →
    y3.core.mem w = y.core.mem w
  int : ∀ w, ¬ InZones k w → y3.intMem w = y.intMem w
  ptrs : ∀ q < 400, y3.core.ptrs q = y.core.ptrs q
  regs : ∀ q < 400, y3.core.regs q = y.core.regs q
end LindbladStructLearn.Mach.M11.PC

namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
def cB (k : ℕ) : ℕ := cEP k + cURSP k + 8 * k + 56
end LindbladStructLearn.Mach.M11.PC

namespace LindbladStructLearn.Mach.M11.PC
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
structure PI (k n : ℕ) (p : ℤ) (t τ : ℝ) (s : MState) (j : ℕ) (y : MState) : Prop where
  U : UCtx k n p t y
  p410 : y.core.ptrs 410 = recA k p j
  p411 : y.core.ptrs 411 = j
  z : ∀ j' < j, rdC y (scC k n p j' + 2) = Zspec k n t τ (exOf k n p s) (elOf k p s) (Dseq k n j')
  mem : ∀ w, ¬ Wr k n p j w → y.core.mem w = s.core.mem w
  int : ∀ w, ¬ InZones k w → y.intMem w = s.intMem w
  ptrs : ∀ q < 400, y.core.ptrs q = s.core.ptrs q
  regs : ∀ q < 400, y.core.regs q = s.core.regs q
end LindbladStructLearn.Mach.M11.PC

namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def iwP : Instr → List ℕ
  | .core (.pset q _) => [q]
  | .core (.pcopy q q') => if q = q' then [] else [q]
  | .core (.pinc q) => [q]
  | .core (.pdec q) => [q]
  | .pointerAdd d _ _ => [d]
  | .pointerSub d _ _ => [d]
  | .integerLoad d _ => [d]
  | _ => []
end LindbladStructLearn.Mach.M11.PD

namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def iwR : Instr → List ℕ
  | .core (.const d _) => [d]
  | .core (.add d _ _) => [d]
  | .core (.sub d _ _) => [d]
  | .core (.mul d _ _) => [d]
  | .core (.div d _ _) => [d]
  | .core (.load d _) => [d]
  | .pointerReal d _ => [d]
  | _ => []
end LindbladStructLearn.Mach.M11.PD

namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def iSt : Instr → Bool
  | .core (.store _ _) => true
  | _ => false
end LindbladStructLearn.Mach.M11.PD

namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def iISt : Instr → Bool
  | .integerStore _ _ => true
  | _ => false
end LindbladStructLearn.Mach.M11.PD

namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def wP : Stmt2 → List ℕ
  | .ins i => iwP i
  | .seq a b => wP a ++ wP b
  | .loop _ _ b => wP b
  | .ite _ _ a b => wP a ++ wP b
  | .iteR _ a b => wP a ++ wP b
end LindbladStructLearn.Mach.M11.PD

namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def wR : Stmt2 → List ℕ
  | .ins i => iwR i
  | .seq a b => wR a ++ wR b
  | .loop _ _ b => wR b
  | .ite _ _ a b => wR a ++ wR b
  | .iteR _ a b => wR a ++ wR b
end LindbladStructLearn.Mach.M11.PD

namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def noSt : Stmt2 → Bool
  | .ins i => !iSt i
  | .seq a b => noSt a && noSt b
  | .loop _ _ b => noSt b
  | .ite _ _ a b => noSt a && noSt b
  | .iteR _ a b => noSt a && noSt b
end LindbladStructLearn.Mach.M11.PD

namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def noISt : Stmt2 → Bool
  | .ins i => !iISt i
  | .seq a b => noISt a && noISt b
  | .loop _ _ b => noISt b
  | .ite _ _ a b => noISt a && noISt b
  | .iteR _ a b => noISt a && noISt b
end LindbladStructLearn.Mach.M11.PD

namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
def IsW (k n : ℕ) (p : ℤ) (w : ℤ) : Prop := ∃ j < Rec.Kc k n, w = scC k n p j + 4 ∨ w = scC k n p j + 5
end LindbladStructLearn.Mach.M11.PD

namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
structure Bs (k n : ℕ) (p : ℤ) (s0 s : MState) : Prop where
  ptrs : ∀ q, (q < 410 ∨ q = 447) → s.core.ptrs q = s0.core.ptrs q
  regs : ∀ q, (q < 541 ∨ q = 550) → s.core.regs q = s0.core.regs q
  int : ∀ w, ¬ InZones k w → s.intMem w = s0.intMem w
  mem : ∀ w, ¬ IsW k n p w → s.core.mem w = s0.core.mem w
end LindbladStructLearn.Mach.M11.PD

namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
def addwcRest : Stmt2 := sq [rld 559 557, rmu 560 593 541,
  rmu 595 594 542, rsu 560 560 595, rad 559 559 560, rst 557 559, pin 557, rld 559 557, rmu 560 593 542,
  rmu 595 594 541, rad 560 560 595, rad 559 559 560, rst 557 559]
end LindbladStructLearn.Mach.M11.PD

namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
def tBody : Stmt2 := sq [ild 564 562, ist 561 564, ist 562 10, pde 561, pde 562, pin 563]
end LindbladStructLearn.Mach.M11.PD

namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
def Vr (k R0 : ℕ) (V : ℕ → ℤ) (i : ℕ) : ℤ :=
  if k + 1 ≤ i ∧ i < 1 + k + R0 then V (i + k) else if 1 + 2 * k ≤ i ∧ i < 1 + 2 * k + R0 then 0 else V i
end LindbladStructLearn.Mach.M11.PD

namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
def eqBody : Stmt2 := sq [ild 549 547, .ite 549 10 (sq [rsu 544 550 544, ild 551 545, ild 552 546,
    psb 553 551 552, .ite 553 10 skp (ps 543 0), psb 553 552 551, .ite 553 10 skp (ps 543 0)]) skp,
    pin 545, pin 546, pde 547, pin 548]
end LindbladStructLearn.Mach.M11.PD

namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
def nz (w r : ℕ) : ℕ := ((List.range r).filter (fun r' => bit w r' != 1)).length
end LindbladStructLearn.Mach.M11.PD

namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
def FrM (k : ℕ) (y1 y2 : MState) : Prop :=
  (∀ q, (q < 435 ∨ q = 447) → y2.core.ptrs q = y1.core.ptrs q) ∧
  (∀ q, (q < 543 ∨ q = 550) → y2.core.regs q = y1.core.regs q) ∧
  (∀ a, (∀ i ≤ 3 * k, a ≠ zb k 0 - i) → y2.intMem a = y1.intMem a)
end LindbladStructLearn.Mach.M11.PD

namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
def WAcc (k n : ℕ) (p : ℤ) (Z : ℂ) (y1 y2 : MState) (L : List (ℕ × ℂ)) : Prop :=
  (∀ j < Rec.Kc k n, rdC y2 (scC k n p j + 4) = rdC y1 (scC k n p j + 4) +
    (L.map fun pc => if pc.1 = j then pc.2 * Z else 0).sum) ∧
  (∀ a, ¬ IsW k n p a → y2.core.mem a = y1.core.mem a)
end LindbladStructLearn.Mach.M11.PD

namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
def wIte : Stmt2 := .ite 437 10 skp (sq [psb 556 431 435, .ite 556 10 (rcn 555 2) skp])
end LindbladStructLearn.Mach.M11.PD

namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
def tD (k : ℕ) (D : ℕ → ℕ) (w : ℕ) : ℕ → ℕ :=
  compD k D (fun r => bit w r == 1) (fun r => D (1 + 2 * k + r)) (fun _ => 0)
end LindbladStructLearn.Mach.M11.PD

namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
def xcB : Stmt2 := .ite 571 10 skp (ps 565 1)
end LindbladStructLearn.Mach.M11.PD

namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
def xcC : Stmt2 := .ite 570 10 skp (sq [psb 572 570 571, .ite 572 10 (sq [psb 572 571 570,
  .ite 572 10 (ps 566 0) skp]) skp])
end LindbladStructLearn.Mach.M11.PD

namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
def xcBody : Stmt2 := sq [ild 570 567, ild 571 568, xcB, xcC, pin 567, pin 568, pin 569]
end LindbladStructLearn.Mach.M11.PD

namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
def XSEL (k : ℕ) : Stmt2 := .ite 565 10 skp (.ite 566 10 skp (XCOMP k))
end LindbladStructLearn.Mach.M11.PD

namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
def anyP (k : ℕ) (D : ℕ → ℕ) (r : ℕ) : Prop := ∃ r' < r, D (1 + 2 * k + r') ≠ 0
end LindbladStructLearn.Mach.M11.PD

namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
def allP (k : ℕ) (D : ℕ → ℕ) (r : ℕ) : Prop := ∀ r' < r, D (1 + k + r') = 0 ∨ D (1 + k + r') ≠ D (1 + 2 * k + r')
end LindbladStructLearn.Mach.M11.PD

namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
def xSA : Stmt2 := sq [ild 582 575, ild 583 576, ild 584 577, pad 585 583 583, pad 585 585 585,
  pad 585 585 584, pad 586 585 47, ild 587 586, pad 588 587 587, pad 588 588 588, pad 588 588 583, ps 589 20,
  pad 588 588 589, ild 590 588, pad 574 574 590]
end LindbladStructLearn.Mach.M11.PD

namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
def xX1 : Stmt2 := .ite 574 43 skp (psb 574 574 47)
end LindbladStructLearn.Mach.M11.PD

namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
def xX2 : Stmt2 := .ite 587 10 skp (sq [ist 578 582, ist 579 587, ist 580 10, pde 578, pde 579, pde 580, pin 573])
end LindbladStructLearn.Mach.M11.PD

namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
def xSD : Stmt2 := sq [pin 575, pin 576, pin 577, pin 581]
end LindbladStructLearn.Mach.M11.PD

namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
def mX (k : ℕ) (D : ℕ → ℕ) (r : ℕ) : ℕ := lmN (D (1 + k + r)) (D (1 + 2 * k + r))
end LindbladStructLearn.Mach.M11.PD

namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
def LX (k : ℕ) (D : ℕ → ℕ) (r : ℕ) : List ℕ := (List.range r).filter (fun r' => mX k D r' != 0)
end LindbladStructLearn.Mach.M11.PD

namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
def EX (k : ℕ) (D : ℕ → ℕ) (r : ℕ) : ℕ := ∑ r' ∈ Finset.range r, phN (mX k D r') (D (1 + k + r'))
end LindbladStructLearn.Mach.M11.PD

namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
def XInv (k : ℕ) (D : ℕ → ℕ) (a0 : ℤ) (y0 : MState) (r : ℕ) (y : MState) : Prop :=
  (∀ a, (∀ i ≤ 3 * k, a ≠ zb k 0 - i) → y.intMem a = y0.intMem a) ∧ y.core.mem = y0.core.mem ∧
  y.core.regs = y0.core.regs ∧ (∀ q, q < 573 → y.core.ptrs q = y0.core.ptrs q) ∧
  y.core.ptrs 573 = (LX k D r).length ∧ y.core.ptrs 574 = ((EX k D r % 4 : ℕ) : ℤ) ∧
  y.core.ptrs 575 = a0 + 1 + r ∧ y.core.ptrs 576 = a0 + 1 + k + r ∧ y.core.ptrs 577 = a0 + 1 + 2 * k + r ∧
  y.core.ptrs 578 = zb k 0 - 1 - (LX k D r).length ∧ y.core.ptrs 579 = zb k 0 - 1 - k - (LX k D r).length ∧
  y.core.ptrs 580 = zb k 0 - 1 - 2 * k - (LX k D r).length ∧ y.core.ptrs 581 = r ∧
  (∀ i < (LX k D r).length, y.intMem (zb k 0 - 1 - i) = D (1 + (LX k D r).getD i 0) ∧
    y.intMem (zb k 0 - 1 - k - i) = mX k D ((LX k D r).getD i 0) ∧ y.intMem (zb k 0 - 1 - 2 * k - i) = 0)
end LindbladStructLearn.Mach.M11.PD

namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
def zBody : Stmt2 := sq [ist 578 10, ist 579 10, ist 580 10, pde 578, pde 579, pde 580, pin 591]
end LindbladStructLearn.Mach.M11.PD

namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
def WSEL : Stmt2 := .ite 574 10 (sq [rcn 593 1, rcn 594 0]) (.ite 574 11 (sq [rcn 593 0, rcn 594 (-1)])
    (.ite 574 45 (sq [rcn 593 (-1), rcn 594 0]) (sq [rcn 593 0, rcn 594 1])))
end LindbladStructLearn.Mach.M11.PD

namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
def xDv (k : ℕ) (D : ℕ → ℕ) : ℕ → ℕ := compD k D (fun r => mX k D r != 0) (mX k D) (fun _ => 0)
end LindbladStructLearn.Mach.M11.PD

namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
def MID (k : ℕ) : Stmt2 := .ite 543 10 skp (sq [RESTR k 2, .ite 436 10 (WLOOK k) (WTRANS k)])
end LindbladStructLearn.Mach.M11.PD

namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
def pre6L : List Stmt2 := [psb 540 410 402, pin 540, pin 540, rld 541 540, pin 540, rld 542 540]
end LindbladStructLearn.Mach.M11.PD

namespace LindbladStructLearn.Mach.M11.PD
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.M11
variable {k n : ℕ}
def cPC (k : ℕ) : ℕ := 2 ^ k * (200 * k + 202) + 300 * k + 300
end LindbladStructLearn.Mach.M11.PD

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
def R4 : Stmt2 := B.sq [.ite 430 10 (B.sq [rcn 607 0, rcn 608 0]) P4COMP, P4STORE, pad 410 410 18, pin 411]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
def x4 (idx : Prop) [Decidable idx] (a c ρ : ℝ) : ℝ × ℝ :=
  if idx then (if a * a + c * c - ρ * ρ ≤ 0 then 0 else a, if a * a + c * c - ρ * ρ ≤ 0 then 0 else c) else (0, 0)
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
def ITE4 : Stmt2 := .ite 430 10 (B.sq [rcn 607 0, rcn 608 0]) P4COMP
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
def ST4 : Stmt2 := B.sq [P4STORE, pad 410 410 18, pin 411]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
open Classical in
def Xv (k n : ℕ) (p : ℤ) (s : MState) (j : ℕ) : ℝ × ℝ :=
  x4 (isIdxD k (Dseq k n j)) (s.core.mem (bkC k n p j) - s.core.mem (scC k n p j + 4))
    (s.core.mem (bkC k n p j + 1) - s.core.mem (scC k n p j + 4 + 1)) (s.core.mem (-3))
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
structure Prog11Placed (P : Program) (k : ℕ) : Prop where
  upd : Placed P (aU11 k) ((UPD11 k).comp (aU11 k))
  j1 : P[aU11 k + (UPD11 k).len]? = some (.core (.pjle 615 613 (aF11 k)))
  j2 : P[aU11 k + (UPD11 k).len + 1]? = some (.core (.pjle 0 0 aR))
  hf : P[aF11 k]? = some (.halt 12)
  init : Placed P (aI11 k) ((INIT11 k).comp (aI11 k))
  j3 : P[aI11 k + (INIT11 k).len]? = some (.core (.pjle 0 0 aR))
  updwf : (UPD11 k).WF
  initwf : (INIT11 k).WF
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
variable {n k : ℕ}
structure DInv11 (hn : 1 ≤ n) (Prm : RParams) (g : ℝ) (d : ℕ) (el : Idx n k → ℂ) (D0 : List ℝ)
    (j : ℕ) (x : Idx n k → ℂ) (V : MState) : Prop where
  pc : V.core.pc = aR
  out : V.output = none
  C : CInv n k Prm V
  ij : V.intMem (-1) = j
  iDn : V.intMem (-2) = Dn k n (V.core.ptrs 12)
  iRm : V.intMem (-3) = n + k + 6
  tabs : TabsOK k n V.intMem
  mτ : V.core.mem (-2) = (g / 2 ^ j) / (800 * 16 ^ k * d)
  mρ : V.core.mem (-3) = (g / 2 ^ j) / (4 * d)
  bk : ∀ jr < Kc k n, ∀ h : isIdxD k (Dseq k n jr), rdC V (bkC k n (V.core.ptrs 12) jr) = x (idxOf hn jr h)
  val : ∀ jr < Kc k n, validD k (Dseq k n jr) →
    V.core.mem (recA k (V.core.ptrs 12) jr + 3 * k + 1) = (ext x (pairOf n k (Dseq k n jr))).re ∧
    V.core.mem (recA k (V.core.ptrs 12) jr + 3 * k + 2) = (ext x (pairOf n k (Dseq k n jr))).im
  el : ∀ jr < Kc k n, ∀ h : isIdxD k (Dseq k n jr), elOf k (V.core.ptrs 12) V jr = el (idxOf hn jr h)
  dur : V.durations = D0
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
variable {n k : ℕ}
def step11 (k : ℕ) (g : ℝ) (d j : ℕ) (t : ℝ) (ex el x : Idx n k → ℂ) : Idx n k → ℂ :=
  roundVec ((g / 2 ^ j) / (4 * d))
    (x - (Amat n k)⁻¹.mulVec (roundVec ((g / 2 ^ j) / (800 * 16 ^ k * d)) (Urs.FKhat n k t ex el)))
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def M11p (k : ℕ) : Program :=
  (((prog55 k).set 0 (.core (.pjle 0 0 (aT11 k)))).set aH (.core (.pjle 0 0 (aI11 k)))).set (aJ k)
    (.core (.pjle 0 0 (aU11 k)))
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def t1 : List Instr := PRE11a.comp 0
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def t2 (k : ℕ) : List Instr := [.core (.jle 303 (aZ11 k)), .core (.pjle 320 10 (aZ11 k))]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def t3 (k : ℕ) : List Instr := (PRE11b k).comp (aT11 k + PRE11a.len + 2)
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def t4 (k : ℕ) : List Instr := [.core (.pjle 0 0 (aPRE k))]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def t5 : List Instr := [.core (.pset 305 2), .halt 305]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def t6 (k : ℕ) : List Instr := (INIT11 k).comp (aI11 k)
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def t7 : List Instr := [.core (.pjle 0 0 aR)]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def t8 (k : ℕ) : List Instr := (UPD11 k).comp (aU11 k)
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def t9 (k : ℕ) : List Instr := [.core (.pjle 615 613 (aF11 k)), .core (.pjle 0 0 aR), .halt 12]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def pre11bCost (T : ℕ) : ℕ := 6 + ((T + 1) * (6 + 2) + 1) + 16
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
abbrev s11 (n d : ℕ) (g ε δ : ℝ) : MState := goalInput n d g ε δ
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513 LindbladStructLearn.Mach.S13
variable {n k : ℕ}
open Classical in
def ffin11 (n k : ℕ) (lam : Pauli n × Pauli n → ℂ) (ε : ℝ) (s : MState) : ℝ≥0∞ :=
  if Halted s ∧ b1Norm (decodeLindblad n k s - lam) ≤ ε ∧ ∀ Q, ‖decodeLindblad n k s Q - lam Q‖ ≤ ε then 1 else 0
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513 LindbladStructLearn.Mach.S13
variable {n k : ℕ}
def Br11 (k n Cr : ℕ) : ℕ := Cr + updCost11 k (Kc k n) + 3
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513 LindbladStructLearn.Mach.S13
variable {n k : ℕ}
def it11 (n k d : ℕ) (g t : ℝ) (el : Idx n k → ℂ) (ex : ℕ → Idx n k → ℂ) (j : ℕ) : Idx n k → ℂ :=
  alg4Iter n k d g (fun j _ => Urs.FKhat n k t (ex j) el) j
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def inZ (k : ℕ) (p D : ℤ) (j : ℕ) (w : ℤ) : Prop :=
  ∃ jr < j, w = recA k p jr - D ∨ w = recA k p jr - D + 1 ∨ w = recA k p jr + 3 * k + 1 ∨
    w = recA k p jr + 3 * k + 2
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def TBpre (k : ℕ) : List Stmt2 := [B.ps 428 (3 * k), B.psb 428 428 425, B.ps 427 4, .ite 428 46 (B.pcp 427 0) B.skp,
  .ite 428 10 (B.sq [B.pcp 427 46, B.pin 427]) B.skp, B.ps 429 0, B.ps 430 0, B.pcp 431 420, B.pcp 432 427, B.pin 432]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
def tabsCost (k n : ℕ) : ℕ := 3 + (3 * k * (2 + 2) + 1) + 3 + ((3 * k + 1) * (6 * (n + k) + 48 + 2) + 1)
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
def P1L : List Stmt2 := [B.rcn 550 0, B.pcp 401 12, B.pin 401, B.ps 402 0] ++
  (.loop 14 402 (B.sq [B.pad 401 401 18, B.pin 402]) :: [B.ps 403 100, B.pad 401 401 403, B.ps 400 (-2),
    B.ist 400 401, B.pcp 404 0, B.pad 404 404 46, B.ps 405 6, B.pad 404 404 405, B.ps 400 (-3), B.ist 400 404])
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
def P3L : List Stmt2 := [B.pcp 410 12, B.pin 410, B.ps 411 0] ++ [.loop 14 411 I0BODY]
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
def P4L (k : ℕ) : List Stmt2 := [B.ps 400 (-1), B.ps 406 0, B.ist 400 406, B.ps 407 2, B.rld 610 407,
  B.rcn 611 (C1K11 k * c0K11 k), B.rmu 610 610 611, B.ps 407 1, B.ild 408 407, B.rcn 612 1, B.ps 409 0] ++
  (.loop 408 409 (B.sq [B.rad 612 612 612, B.pin 409]) :: [B.rmu 610 610 612, B.rcn 613 (1 / (800 * 16 ^ k)),
    B.rmu 614 610 613, B.ps 407 (-2), B.rst 407 614, B.rcn 613 (1 / 4), B.rmu 614 610 613, B.ps 407 (-3),
    B.rst 407 614])
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513 LindbladStructLearn.Mach.S13 LindbladStructLearn.Mach.A1
variable {n k : ℕ}
def Ntot11 (k n d : ℕ) (g ε δ : ℝ) (Cr : ℕ) : ℕ :=
  50 + 10 * T11 g ε + phase1Cost k n (c0K11 k / g) (eta11 k g ε d) δ +
    (initCost11 k n (Kc k n) (T11 g ε) + 1) + T11 g ε * Br11 k n Cr
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513 LindbladStructLearn.Mach.S13 LindbladStructLearn.Mach.A1
variable {n k : ℕ}
open Classical in
def elH (k : ℕ) (H : MState) (a : Idx n k) : ℂ :=
  if hh : ∃ jr, jr < Kc k n ∧ validD k (Dseq k n jr) ∧ pairOf n k (Dseq k n jr) = a.1 then
    Ehat k H (Classical.choose hh) else 0
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
variable {n k : ℕ}
def D1K (k : ℕ) : ℝ := 4 * (65538 * 32 ^ k) * c0K11 k * C1K11 k ^ 2
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach LindbladStructLearn.Mach.B
open LindbladStructLearn.Rec
variable {n k : ℕ}
def D2K (k : ℕ) : ℝ := 4 * (65538 * 32 ^ k) * C1K11 k ^ 2
end LindbladStructLearn.Mach.M11

namespace LindbladStructLearn.Mach.M11
open LindbladStructLearn.Urs
def IsQ (x : ℝ) : Prop := ∃ q : ℚ, x = q
end LindbladStructLearn.Mach.M11


