-- Prove2me | Definitions.hex_8c.hex_83.Def_FacilityIncompatibilities_UniformMatroid_LSCpu
-- name    : FacilityIncompatibilities_UniformMatroid_LSCpu
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T00:04:27.652282+00:00
-- url     : https://prove2.me/theorems/8c837f11-ba25-53cc-907f-cfdd08b5d0ec
-- title:
--   CPU of the local-search oracle machine
-- statement:
--   The CPU of the oracle Turing machine that runs the local search of Theorem 3, in the request/response protocol `OracleDriver` (a pure function from request words to response words).
--
--   A **micro state** is a macro state of the local search together with the oracle answers received so far for the queries of that macro state. It is encoded with the counts $n,m$ in unary and every other number in binary (`msEnc`, `microEnc`, with decoders).
--
--   * An initial request $00x$ parses the input $x$ and responds with the first query of the initial macro state.
--   * A continuing request $1\cdot\mathrm{done}\cdot\alpha\cdot\mathrm{frame}(q)\cdot\mathrm{frame}(s)$ appends the oracle answer $\alpha$ to the micro state $s$; once all queries of the macro state are answered it performs one macro step. It then responds with the next query, or — when the local search is done — with a final record carrying the output word.
--   * A final request returns the stored output word.
--
--   This CPU is polynomial-time computable and, combined with the generic compilation of such CPUs into oracle Turing machines, yields the machine of Theorem 3.
-- source:
--   Wu–Friggstad, Facility Location with Customer Incompatibilities (STOC 2027 submission #664), Theorem 3 (polynomial-time oracle algorithm); request/response protocol of StudentTeacher976 OracleDriver

import Definitions.hex_14.hex_3e.Def_FacilityIncompatibilities_UniformMatroid_LSAlgo
import Definitions.hex_0e.hex_a1.Def_StudentTeacher976_Adaptivity_OracleProtocol
import Definitions.hex_66.hex_00.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Decoder
import Definitions.hex_3b.hex_a3.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Decoder_Nat
namespace FacilityIncompatibilities.UniformMatroid.LS
open Turing.MultiTapeTM QAdvFew.PoQOracle.OTM.FiniteControl
abbrev Micro := MS × List Bool
def parEnc : Par ↪ List Bool :=
  encPair encUnary (encPair encUnary (encPair (encList encNat)
    (encPair encNat (encPair encNat (encPair encNat encNat)))))
def ctlEnc : Ctl ↪ List Bool :=
  encPair encNat (encPair encNat (encPair encNat (encPair encBool encBool)))
def curEnc : Cur ↪ List Bool := encPair (encList encBool) (encPair encNat (encList encNat))
def candEnc : Cand ↪ List Bool :=
  encPair (encList encBool) (encPair (encList encNat) (encList encNat))
def msEnc : MS ↪ List Bool := encPair parEnc (encPair ctlEnc (encPair curEnc candEnc))
def microEnc : Micro ↪ List Bool := encPair msEnc (encList encBool)
noncomputable def parDec : Decoder parEnc :=
  Decoder.unary.pair (Decoder.unary.pair (Decoder.nat.list.pair
    (Decoder.nat.pair (Decoder.nat.pair (Decoder.nat.pair Decoder.nat)))))
noncomputable def ctlDec : Decoder ctlEnc :=
  Decoder.nat.pair (Decoder.nat.pair (Decoder.nat.pair (Decoder.bool.pair Decoder.bool)))
noncomputable def curDec : Decoder curEnc :=
  Decoder.bool.list.pair (Decoder.nat.pair Decoder.nat.list)
noncomputable def candDec : Decoder candEnc :=
  Decoder.bool.list.pair (Decoder.nat.list.pair Decoder.nat.list)
noncomputable def msDec : Decoder msEnc := parDec.pair (ctlDec.pair (curDec.pair candDec))
noncomputable def microDec : Decoder microEnc := msDec.pair Decoder.bool.list
def respond (st : MS) (ans : List Bool) : List Bool :=
  if isDone st = true then OracleDriver.record true false [] (outWord st)
  else OracleDriver.record false false ((queries st).getD ans.length []) (microEnc (st, ans))
def advance (a b : ℕ) (α : Bool) (st : MS) (ans : List Bool) : Micro :=
  if (ans ++ [α]).length < (queries st).length then (st, ans ++ [α])
  else (macroStep a b (ans ++ [α]) st, [])
noncomputable def cpu (a b Kc : ℕ) (w : List Bool) : List Bool :=
  if w.headD false then
    let s := microDec.decode ((frames (w.drop 3)).tail.headD [])
    let s' := advance a b (w.getD 2 false) s.1 s.2
    respond s'.1 s'.2
  else if (w.drop 1).headD false then (frames (w.drop 3)).tail.headD []
  else respond (initFromInput a b Kc (w.drop 2)) []
end FacilityIncompatibilities.UniformMatroid.LS


