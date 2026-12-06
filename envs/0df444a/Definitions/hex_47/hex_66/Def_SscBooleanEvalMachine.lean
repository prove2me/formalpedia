-- Prove2me | Definitions.hex_47.hex_66.Def_SscBooleanEvalMachine
-- name    : SscBooleanEvalMachine
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:57:53.848708+00:00
-- url     : https://prove2.me/theorems/47662c2c-2e91-5379-877a-b0ce90f96dba
-- title:
--   Fixed program for Boolean tensor entries
-- statement:
--   The program locates a vertex description, evaluates its gate list or equality predicate, and writes the requested number of bits.

import Definitions.hex_fe.hex_7f.Def_SscWordBlocks
import Definitions.hex_da.hex_f8.Def_SscNetworkReader

namespace Ssc.D1.VertexProgram

open Ssc.WordCode
open Ssc.WordCode.Block

abbrev Reg := Fin 20
abbrev Code := Block 20

abbrev input : Reg := 0
abbrev prec : Reg := 1
abbrev leftCount : Reg := 2
abbrev rightCount : Reg := 3
abbrev allRows : Reg := 4
abbrev savedRows : Reg := 5
abbrev index_ : Reg := 6
abbrev arity : Reg := 7
abbrev width : Reg := 8
abbrev junk : Reg := 9
abbrev unaryFlag : Reg := 10
abbrev description : Reg := 11
abbrev wires : Reg := 12
abbrev reverseBits : Reg := 13
abbrev gates : Reg := 14
abbrev suffix : Reg := 15
abbrev leftValue : Reg := 16
abbrev rightValue : Reg := 17
abbrev outBit : Reg := 18
abbrev testCount : Reg := 19

abbrev readN (src dst : Reg) (hd : src≠dst := by decide)
    (hs : src≠unaryFlag := by decide) (ht : dst≠unaryFlag := by decide) : Code :=
  Block.unary src dst unaryFlag hd hs ht

def discardNumber : Code := readN input junk
def dropSymbol : Code := seq (tail input) (tail input)
def rowPrefix : Code := series [readN input arity,times arity discardNumber,readN input width]
def skipRow : Code := seq rowPrefix (times width dropSymbol)

/-- After the two vertex tables, the query gives the side, a row index on that side, and
the argument bits. The preserved start of the tables is used to select that one row. -/
def headerFields : Code := series [
  discardNumber,readN input prec,discardNumber,readN input leftCount,readN input rightCount,discardNumber]
def saveTables : Code := series [assign savedRows input,assign allRows leftCount,append allRows rightCount]
def skipTables : Code := times allRows skipRow
def header : Code := seq headerFields (seq saveTables skipTables)

def rowIndex : Code := readPair input (readN input index_) (seq (readN input index_) (append index_ leftCount))

def saveHead (src dst : Reg) : Code := branch src (storeBit dst false) (storeBit dst false) (storeBit dst true)
def readArgs : Code := series [clear wires,clear reverseBits,
  drainPairs input (push reverseBits false) (push reverseBits true),
  saveHead reverseBits outBit,moveRev reverseBits wires]

def selectedRow : Code := series [assign input savedRows,times index_ skipRow,rowPrefix,
  clear reverseBits,times width (readPair input (push reverseBits false) (push reverseBits true)),
  clear description,moveRev reverseBits description]

/-- Indices in the circuit count from its input wires; an out-of-range operand has value false. -/
def getWire (dst : Reg) : Code := series [readN description index_,assign suffix wires,
  times index_ (tail suffix),saveHead suffix dst]

def readLiteral : Code := readPair description (storeBit outBit false) (storeBit outBit true)
def readNegation : Code := seq (getWire leftValue)
  (branch leftValue (storeBit outBit true) (storeBit outBit true) (storeBit outBit false))
def combine (isOr : Bool) : Code :=
  if isOr then branch leftValue (assign outBit rightValue) (assign outBit rightValue) (storeBit outBit true)
  else branch leftValue (storeBit outBit false) (storeBit outBit false) (assign outBit rightValue)

def readBinary (isOr : Bool) : Code := series [getWire leftValue,getWire rightValue,combine isOr]

def gate : Code := seq (readPair description
  (readPair description readLiteral readNegation)
  (readPair description (readBinary false) (readBinary true))) (append wires outBit)

def circuit : Code := seq (readN description gates) (times gates gate)

/-- Test each wire against the first argument. The empty list passes. -/
def consumeBit (expected x : Bool) : Code :=
  if x=expected then tail wires else seq (tail wires) (storeBit outBit false)

def equalityStep (b : Bool) : Code := branch wires skip (consumeBit b false) (consumeBit b true)

def allValue (b : Bool) : Code := series [storeBit outBit true,assign testCount wires,
  times testCount (equalityStep b) (by cases b <;> decide)]

def equality : Code := branch wires (storeBit outBit true) (allValue false) (allValue true)

def writeOutput : Code :=
  let nonempty := series [tail prec,times prec (push input false),
    branch outBit (push input false) (push input false) (push input true)]
  seq (clear input) (branch prec skip nonempty nonempty)

/-- The single fixed program for all Boolean entry queries, including zero precision,
empty circuits and arbitrary gate operands. Its answer is written to register zero. -/
def evaluator : Proc 20 :=
  (series [header,rowIndex,readArgs,selectedRow,readPair description equality circuit,writeOutput]).proc

end Ssc.D1.VertexProgram


