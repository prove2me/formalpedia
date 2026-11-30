-- Prove2me | Definitions.hex_82.hex_06.Def_GL2QFT_Circuits_BranchInputOperands
-- name    : GL2QFT_Circuits_BranchInputOperands
-- status  : Definition
-- author  : @marozols
-- created : 2026-11-30T07:25:25.621066+00:00
-- url     : https://prove2.me/theorems/8206516a-8ca2-536b-9af5-4a90e7d61584
-- title:
--   Registers for the repeated-root character phase
-- statement:
--   The scalar is $1/2$ on the odd-characteristic repeated-root input $t=1/4$ and $1$ elsewhere. The register views describe keeping $t$ and the character label, recording the scalar, and reading its logarithm as a cyclic exponent.
-- source:
--   Quantum Fourier transform toolbox, arXiv:2608.28573, repeated-root branch of the GL(2,q) transform. Circuit factorization using the Prove2Me field-logarithm and cyclic phase-multiplication primitives.

import Definitions.hex_83.hex_ea.Def_GL2QFT_Circuits_BranchPhases
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms
namespace GL2QFT.Circuits.BranchInputOperands

/-- The scalar whose multiplicative character supplies the repeated-root phase. -/
def scalar (D : FieldData) (t : D.Fq) : D.Fq :=
  if t ≠ 0 ∧ ringChar D.Fq ≠ 2 ∧ t = (4 : D.Fq)⁻¹ then (2 : D.Fq)⁻¹ else 1

def view (D : FieldData) (p : D.Lab × D.Fq) : D.Fq × (D.Lab × D.Lab) :=
  (p.2,p.1,D.dlogLab (scalar D p.2))

def code (D : FieldData) (p : D.Lab × D.Fq) :=
  appendCode (fun t : D.Fq => D.tagCode (.inl t))
    (appendCode (zmodCode D.labW (D.q-1)) (zmodCode D.labW (D.q-1))) (view D p)

/-- Retain the field parameter and character label while preparing the scalar. -/
def beforeLog (D : FieldData) (p : D.Lab × D.Fq) :=
  appendCode (fun t : D.Fq => D.tagCode (.inl t))
    (appendCode (zmodCode D.labW (D.q-1)) (fun a : D.Fq => D.tagCode (.inl a)))
    (p.2,p.1,scalar D p.2)

/-- The field logarithm emits its answer as a tagged exponent. -/
def tagged (D : FieldData) (p : D.Fq × (D.Lab × D.Lab)) :=
  appendCode (fun t : D.Fq => D.tagCode (.inl t))
    (appendCode (zmodCode D.labW (D.q-1)) (fun a : D.Lab => D.tagCode (.inr a))) p

def plain (D : FieldData) :=
  appendCode (fun t : D.Fq => D.tagCode (.inl t))
    (appendCode (zmodCode D.labW (D.q-1)) (zmodCode D.labW (D.q-1)))

end GL2QFT.Circuits.BranchInputOperands


