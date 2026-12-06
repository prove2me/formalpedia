-- Prove2me | Definitions.hex_ae.hex_08.Def_SscSparseFold
-- name    : SscSparseFold
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:29:38.693538+00:00
-- url     : https://prove2.me/theorems/ae0837bb-a164-579f-b8e9-222e39ce3e3b
-- title:
--   Streaming sparse instances to a client
-- statement:
--   Reconstruct one instance per fingerprint and pass it to the supplied callback.

import Definitions.hex_37.hex_e7.Def_SscShrinkRun

namespace Ssc.SparseFold

open D1 WordCode WordFunction WordRecords Resources SetMask TapeTask

def shared (c env : List Bool) := framed c env
def memo (env x a : List Bool) := framed env (framed x a)
def mid (c env x C a : List Bool) := threeWords (framed c (framed env x)) C a

def enter (s : State) := threeWords (framed (start (s 0)) (memo (rest (s 0)) (s 1) (s 2))) (s 1) []
def enterCode : Columns enter :=
  let p := argument (0:Fin 3)
  arguments (framedWord (firstWord p) (framedWord (tailWords p) (framedWord (argument 1) (argument 2)))) (argument 1) (literal [])

def found (s : State) :=
  let save := rest (s 0)
  mid (start (s 0)) (start save) (start (rest save)) (s 1) (rest (rest save))
def foundCode : Columns found :=
  let p := argument (0:Fin 3)
  let save := tailWords p
  arguments (framedWord (firstWord p) (framedWord (firstWord save) (firstWord (tailWords save)))) (argument 1) (tailWords (tailWords save))

def send (s : State) :=
  let save := rest (s 0)
  threeWords (framed (start save) (framed (start (s 0)) (rest save))) (s 1) (s 2)
def sendCode : Columns send :=
  let p := argument (0:Fin 3)
  let saved := tailWords p
  arguments (framedWord (firstWord saved) (framedWord (firstWord p) (tailWords saved))) (argument 1) (argument 2)

def receive (s : State) :=
  let saved := rest (s 0)
  threeWords (shared (start saved) (start (s 0))) (rest saved) (s 2)
def recvCode : Columns receive :=
  let p := argument (0:Fin 3)
  let save := tailWords p
  arguments (framedWord (firstWord save) (firstWord p)) (tailWords save) (argument 2)

noncomputable def process (P V : TapeTask.Program) (alu : BinaryMagnitude.Sound) :=
  sequence (invoke enterCode foundCode (ShrinkTask.program P alu)) (invoke sendCode recvCode V)
noncomputable def program (P V : TapeTask.Program) (alu : BinaryMagnitude.Sound) := FamilyFold.program P (process P V alu)

variable (c env x C a : List Bool)

theorem enterValue : enter (threeWords (shared c env) x a)=TapeCall.wrapped (threeWords c x []) (memo env x a) := by
  funext i; fin_cases i <;> simp [enter,shared,threeWords,TapeCall.wrapped,(split ..).1,(split ..).2]

theorem foundValue : found (TapeCall.wrapped (threeWords c C []) (memo env x a))=mid c env x C a := by
  simp [found,mid,threeWords,memo,TapeCall.wrapped,Function.update_of_ne,(split ..).1,(split ..).2]

theorem sent : send (mid c env x C a)=TapeCall.wrapped (threeWords env C a) (framed c x) := by
  funext i; fin_cases i <;> simp [send,mid,threeWords,TapeCall.wrapped,(split ..).1,(split ..).2]

theorem received : receive (TapeCall.wrapped (threeWords env C a) (framed c x))=threeWords (shared c env) x a := by
  simp [receive,shared,threeWords,TapeCall.wrapped,Function.update_of_ne,(split ..).1,(split ..).2]

end Ssc.SparseFold


