-- Prove2me | Definitions.hex_0b.hex_e0.Def_SscCoverVisit
-- name    : SscCoverVisit
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:36:09.44954+00:00
-- url     : https://prove2.me/theorems/0be04e49-3781-5a92-98cf-00ea3e9cf6df
-- title:
--   Invoking the sparse solver on one restriction
-- statement:
--   Construct the restricted input, save the caller's state, and return its updated optimum.

import Definitions.hex_e7.hex_5b.Def_SscCoverRestrict
import Definitions.hex_76.hex_0e.Def_SscCoverScan

namespace Ssc.CoverVisit

open D1 WordCode WordFunction WordRecords Resources SetMask TapeTask CoverQueryTask CoverTests

def subenv (env mask : List Bool) := rawWords (CoverRestrict.subcontext (entry env 0) mask) (entry env 1) []
def prepare (s : State) := threeWords (framed (subenv (s 0) (s 1)) (framed (s 0) (s 1))) [] (s 2)
def finish (s : State) := threeWords (start (rest (s 0))) (rest (rest (s 0))) (s 2)

noncomputable def inCode : Columns prepare :=
  let env := argument (0:Fin 3)
  let c := argument (1:Fin 3)
  let slim := triple (CoverRestrict.code (arg env 0) c) (arg env 1) (literal [])
  arguments (framedWord slim (framedWord env c)) (literal []) (argument 2)
def outCode : Columns finish :=
  let memo := tailWords (argument (0:Fin 3))
  arguments (firstWord memo) (tailWords memo) (argument 2)

theorem reduced {n m : ℕ} (sets : Fin m→Finset (Fin n)) (C : Finset (Fin m)) (z : ℕ) :
    subenv (CoverNative.env sets z) (write C)=CoverNative.env (CoverRestrict.restricted sets C) z := by
  simp only [subenv,CoverNative.env,atZero,atOne,CoverRestrict.correct]

theorem setup (e mask a : List Bool) :
    prepare (threeWords e mask a)=TapeCall.wrapped (threeWords (subenv e mask) [] a) (framed e mask) := by
  funext i; fin_cases i <;> rfl

theorem close (e mask slim a : List Bool) :
    finish (TapeCall.wrapped (threeWords slim [] a) (framed e mask))=threeWords e mask a := by
  simp only [finish,TapeCall.wrapped,Function.update_self,(split ..).1,(split ..).2,Function.update_of_ne (by decide : (2:Fin 3)≠0)]
  rfl

theorem run (P : Program) (d : ℕ) : ∃e,∀{B fee : ℕ} (env mask a out : List Bool),2≤B → 0<fee → out.length≤a.length →
    Fits (threeWords env mask a) B →
    (∀H,B≤H → (subenv env mask).length≤H → Executes P d H fee
      (threeWords (subenv env mask) [] a) (threeWords (subenv env mask) [] out)) →
    Executes (invoke inCode outCode P) e B fee (threeWords env mask a) (threeWords env mask out) := by
  obtain ⟨k,bound⟩ := NetworkCall.fieldsBound inCode
  obtain ⟨e,call⟩ := invokeRun inCode outCode P d
  refine ⟨(k+2)*e,?_⟩
  intro B fee env mask a out big positive smaller fit exec
  let slim := subenv env mask
  let memo := framed env mask
  let H := B^(k+2)
  obtain ⟨slack,wide⟩ := NetworkCall.space (k:=k) big
  change B^k+2≤H at slack; change B≤H at wide
  have f := bound B (threeWords env mask a) big fit
  have packLen : (framed slim memo).length≤B^k := f 0
  have actual := packLen
  rw [DirectoryBudget.frameLength] at actual
  have cap : a.length≤B := fit 2
  have xf : Fits (threeWords slim [] a) H := RecursiveDriver.fit3 (by omega) (Nat.zero_le _) (by omega)
  have yf : Fits (threeWords slim [] out) H := RecursiveDriver.fit3 (by omega) (Nat.zero_le _) (by omega)
  have path := call (threeWords env mask a) (threeWords slim [] a) (threeWords slim [] out) memo (big.trans wide) positive
    (fits_mono fit wide) xf yf (fitsWrapped _ _ xf (by change (framed slim memo).length≤H;omega))
    (fitsWrapped _ _ yf (by change (framed slim memo).length≤H;omega)) (by omega) (setup ..) (exec H wide (by change slim.length≤H; omega))
  rw [show finish (TapeCall.wrapped (threeWords slim [] out) memo)=threeWords env mask out from close ..] at path
  exact rescale path

end Ssc.CoverVisit


