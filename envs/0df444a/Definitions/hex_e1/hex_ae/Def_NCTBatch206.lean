-- Prove2me | Definitions.hex_e1.hex_ae.Def_NCTBatch206
-- name    : NCTBatch206
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:46:45.341757+00:00
-- url     : https://prove2.me/theorems/e1ae4591-fda6-54da-be6b-ad4545cd3a53
-- title:
--   Pauli rows and sampler queries as programs
-- statement:
--   The row routines compute the specified coefficients of Pauli checks. The query program transforms the finite sampler data into questions of the corresponding test.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Background/QLD/SamplerQueryProgram.lean
--   Companion modules in the same revision include MIPRE.Background.QLD.PauliRowPrograms.

import Mathlib.Data.List.GetD
import Definitions.hex_d3.hex_28.Def_NCTBatch196
import Definitions.hex_a4.hex_e5.Def_NCTBatch197
import Definitions.hex_94.hex_aa.Def_NCTSof01
import Definitions.hex_8b.hex_91.Def_NCTBatch198
import Definitions.hex_3f.hex_38.Def_NCTBatch047
import Definitions.hex_fc.hex_03.Def_NCTBatch127

/- MIPRE.Background.QLD.PauliRowPrograms -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/






section

/-! # Exact row and binary encodings for the executable Pauli queries -/

noncomputable section
namespace MIPRE.QLD.PauliCL
open Cost SAT Introspection.PauliStageProgram

theorem packRows_fieldEncoding_getD {k m : ℕ} (E : BinField k)
    (x : Coord m → E.carrier) (c : Coord m) :
    (packRows (fieldEncoding E x)).getD (coordNumbering m c).val [] = E.toBits (x c) := by
  have hlen (v : Fin m → E.carrier) : (E.vecBits v).length = m := by simp [BinField.vecBits]
  have hget (v : Fin m → E.carrier) (i : Fin m) :
      (E.vecBits v).getD i.val [] = E.toBits (v i) := by
    simp [BinField.vecBits, List.getD_eq_getElem?_getD, i.isLt]
  cases c with
  | point W i =>
    cases W with
    | X =>
      simp only [fieldEncoding, packRows_apply, coordNumbering_point_X]
      rw [List.getD_append _ _ _ _ (by simpa only [hlen] using i.isLt), hget]
    | Z =>
      simp only [fieldEncoding, packRows_apply, coordNumbering_point_Z]
      rw [List.getD_append_right _ _ _ _ (by simp only [hlen]; omega), hlen,
        Nat.add_sub_cancel_left, List.getD_append _ _ _ _ (by simpa only [hlen] using i.isLt), hget]
  | seed =>
    simp only [fieldEncoding, packRows_apply, coordNumbering_seed]
    rw [List.getD_append_right _ _ _ _ (by simp only [hlen]; omega), hlen,
      List.getD_append_right _ _ _ _ (by simp only [hlen]; omega), hlen]
    simp [show 2 * m - m - m = 0 by omega]
  | direction i =>
    simp only [fieldEncoding, packRows_apply, coordNumbering_direction]
    rw [List.getD_append_right _ _ _ _ (by simp only [hlen]; omega), hlen,
      List.getD_append_right _ _ _ _ (by simp only [hlen]; omega), hlen]
    rw [show 2 * m + 1 + i.val - m - m = i.val + 1 by omega]
    simp only [List.getD_cons_succ]
    rw [List.getD_append _ _ _ _ (by simpa only [hlen] using i.isLt), hget]
  | scalar W =>
    cases W <;> simp only [fieldEncoding, packRows_apply,
      coordNumbering_scalar_X, coordNumbering_scalar_Z]
    all_goals
      rw [List.getD_append_right _ _ _ _ (by simp only [hlen]; omega), hlen,
        List.getD_append_right _ _ _ _ (by simp only [hlen]; omega), hlen]
    · rw [show 3 * m + 1 - m - m = m + 1 by omega]
      simp only [List.getD_cons_succ]
      rw [List.getD_append_right _ _ _ _ (by simp [hlen]), hlen]
      simp
    · rw [show 3 * m + 2 - m - m = (m + 1) + 1 by omega]
      simp only [List.getD_cons_succ]
      rw [List.getD_append_right _ _ _ _ (by simp only [hlen]; omega), hlen]
      simp

theorem packRows_fieldEncoding {k m : ℕ} (E : BinField k)
    (x : Coord m → E.carrier) : packRows (fieldEncoding E x) = numberedRows E x := by
  have hlen : (packRows (fieldEncoding E x)).length = 3 * m + 3 := by
    simp [packRows, fieldEncoding, pointX, pointZ, seed, direction, scalarX, scalarZ,
      BinField.vecBits]
    omega
  apply List.ext_getElem
  · rw [hlen, numberedRows_length]
  · intro i hi hi'
    have hil : i < 3 * m + 3 := by simpa only [hlen] using hi
    let c := (coordNumbering m).symm ⟨i, hil⟩
    have hc : (coordNumbering m c).val = i := by simp [c]
    have he := (packRows_fieldEncoding_getD E x c).trans (numberedRows_getD E x c).symm
    simpa only [hc, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem hi', Option.getD_some] using he

theorem unpackRows_numberedRows {k m : ℕ} (E : BinField k)
    (x : Coord m → E.carrier) : unpackRows (unary m, numberedRows E x) = fieldEncoding E x := by
  rw [← packRows_fieldEncoding]
  exact unpackRows_packRows m _ _ _ _ _ _ (by simp [BinField.vecBits])
    (by simp [BinField.vecBits]) (by simp [BinField.vecBits])

theorem rowInput_correct (k : ℕ) (hk : 1 ≤ k) (j : ℕ) (T : Ty) (r : ℕ)
    (u x : Coord (2 ^ j) → (shoupBinField k hk).carrier) :
    rowInput ((unary k, unary j, unary (2 ^ j)), programTag T, r,
      numberedRows (shoupBinField k hk) u, numberedRows (shoupBinField k hk) x) =
      stageInput k hk j T u x := by
  simp only [rowInput, PolyTimeFun.pair_apply, PolyTimeFun.comp_apply,
    PolyTimeFun.ap₂_apply, PolyTimeFun.fst_apply, PolyTimeFun.snd_apply,
    unpackRows_numberedRows, stageInput]

theorem linearRows_correct (k : ℕ) (hk : 1 ≤ k) (j : ℕ) (hj : j ≤ k)
    (T : Ty) (r : ℕ) (hr1 : 1 ≤ r) (hr3 : r ≤ 3)
    (u x : Coord (2 ^ j) → (shoupBinField k hk).carrier) :
    linearRows ((unary k, unary j, unary (2 ^ j)), programTag T, r,
      numberedRows (shoupBinField k hk) u, numberedRows (shoupBinField k hk) x) =
      numberedRows (shoupBinField k hk)
        ((ExplicitSeed.presentation (Introspection.SeedProgram.selector
          (shoupBinField k hk) j hj) T).mapOfPrefix (r - 1) u x) := by
  change packRows (linear (r, rowInput _)) = _
  rw [rowInput_correct, linear_correct k hk j hj T r hr1 hr3, packRows_fieldEncoding]

theorem binaryInput_correct (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k)
    (j : ℕ) (T : Ty) (r : ℕ)
    (u x : Coord (2 ^ j) → (shoupBinField k hk).carrier) :
    binaryInput ((unary k, unary j, unary (2 ^ j)), programTag T, r,
      CL.toBits (binaryVectorEquiv (shoupSelfDualNormalBasis k hk hodd) u),
      CL.toBits (binaryVectorEquiv (shoupSelfDualNormalBasis k hk hodd) x)) =
      ((unary k, unary j, unary (2 ^ j)), programTag T, r,
        numberedRows (shoupBinField k hk) u, numberedRows (shoupBinField k hk) x) := by
  have hc (m : ℕ) : unary m ++ (unary m ++ (unary m ++ unary 3)) = unary (3 * m + 3) := by
    simp only [unary, ← List.replicate_add]
    congr 1
    omega
  simp only [binaryInput, PolyTimeFun.comp_apply, PolyTimeFun.pair_apply,
    PolyTimeFun.ap₂_apply, PolyTimeFun.append_apply, PolyTimeFun.fst_apply,
    PolyTimeFun.snd_apply, PolyTimeFun.const_apply, hc, decodeBlocksProg_binaryVector k hk hodd]

theorem binaryPresentation_mapOfPrefix {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] {m k : ℕ} [NeZero m]
    (χ : F → Fin m) (b : Module.Basis (Fin k) (ZMod 2) F) (T : Ty)
    (r : ℕ) (u x : Coord m → F) :
    (ExplicitSeed.binaryPresentation χ b T).mapOfPrefix r
      (binaryVectorEquiv b u) (binaryVectorEquiv b x) =
      binaryVectorEquiv b ((ExplicitSeed.presentation χ T).mapOfPrefix r u x) := by
  change (((ExplicitSeed.presentation χ T).downsize b).reindex (binaryCoordEquiv m k)).mapOfPrefix r
    (CL.reindexEquiv (binaryCoordEquiv m k) (CL.downsizeEquiv b u))
    (CL.reindexEquiv (binaryCoordEquiv m k) (CL.downsizeEquiv b x)) = _
  rw [CL.CLFun.mapOfPrefix_reindex, CL.CLFun.mapOfPrefix_downsize]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
    LinearMap.restrictScalars_apply]
  rfl

theorem linearBits_correct (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k)
    (j : ℕ) (hj : j ≤ k) (T : Ty) (r : ℕ) (hr1 : 1 ≤ r) (hr3 : r ≤ 3)
    (u x : Coord (2 ^ j) → (shoupBinField k hk).carrier) :
    linearBits ((unary k, unary j, unary (2 ^ j)), programTag T, r,
      CL.toBits (binaryVectorEquiv (shoupSelfDualNormalBasis k hk hodd) u),
      CL.toBits (binaryVectorEquiv (shoupSelfDualNormalBasis k hk hodd) x)) =
      CL.toBits ((ExplicitSeed.binaryPresentation
        (Introspection.SeedProgram.selector (shoupBinField k hk) j hj)
        (shoupSelfDualNormalBasis k hk hodd) T).mapOfPrefix (r - 1)
        (binaryVectorEquiv (shoupSelfDualNormalBasis k hk hodd) u)
        (binaryVectorEquiv (shoupSelfDualNormalBasis k hk hodd) x)) := by
  change Introspection.BinaryBlock.encodeBlocksProg (unary k, linearRows (binaryInput _)) = _
  rw [binaryInput_correct k hk hodd, linearRows_correct k hk j hj T r hr1 hr3,
    encodeBlocksProg_numberedRows k hk hodd, binaryPresentation_mapOfPrefix]

theorem marginalRows_correct (k : ℕ) (hk : 1 ≤ k) (j : ℕ) (hj : j ≤ k)
    (T : Ty) (r : ℕ) (hr1 : 1 ≤ r) (hr3 : r ≤ 3)
    (u x : Coord (2 ^ j) → (shoupBinField k hk).carrier) :
    marginalRows ((unary k, unary j, unary (2 ^ j)), programTag T, r,
      numberedRows (shoupBinField k hk) u, numberedRows (shoupBinField k hk) x) =
      numberedRows (shoupBinField k hk)
        (((ExplicitSeed.presentation (Introspection.SeedProgram.selector
          (shoupBinField k hk) j hj) T).truncate r).eval x) := by
  change packRows (marginal (r, rowInput _)) = _
  rw [rowInput_correct, marginal_correct k hk j hj T r hr1 hr3, packRows_fieldEncoding]

theorem binaryPresentation_truncate {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] {m k : ℕ} [NeZero m]
    (χ : F → Fin m) (b : Module.Basis (Fin k) (ZMod 2) F) (T : Ty)
    (r : ℕ) (x : Coord m → F) :
    ((ExplicitSeed.binaryPresentation χ b T).truncate r).eval (binaryVectorEquiv b x) =
      binaryVectorEquiv b (((ExplicitSeed.presentation χ T).truncate r).eval x) := by
  change ((((ExplicitSeed.presentation χ T).downsize b).reindex (binaryCoordEquiv m k)).truncate r).eval
    (CL.reindexEquiv (binaryCoordEquiv m k) (CL.downsizeEquiv b x)) = _
  rw [CL.CLFun.truncate_reindex, CL.CLFun.eval_reindex, CL.CLFun.eval_truncate_downsize]
  rfl

theorem marginalBits_correct (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k)
    (j : ℕ) (hj : j ≤ k) (T : Ty) (r : ℕ) (hr1 : 1 ≤ r) (hr3 : r ≤ 3)
    (u x : Coord (2 ^ j) → (shoupBinField k hk).carrier) :
    marginalBits ((unary k, unary j, unary (2 ^ j)), programTag T, r,
      CL.toBits (binaryVectorEquiv (shoupSelfDualNormalBasis k hk hodd) u),
      CL.toBits (binaryVectorEquiv (shoupSelfDualNormalBasis k hk hodd) x)) =
      CL.toBits (((ExplicitSeed.binaryPresentation
        (Introspection.SeedProgram.selector (shoupBinField k hk) j hj)
        (shoupSelfDualNormalBasis k hk hodd) T).truncate r).eval
        (binaryVectorEquiv (shoupSelfDualNormalBasis k hk hodd) x)) := by
  change Introspection.BinaryBlock.encodeBlocksProg (unary k, marginalRows (binaryInput _)) = _
  rw [binaryInput_correct k hk hodd, marginalRows_correct k hk j hj T r hr1 hr3,
    encodeBlocksProg_numberedRows k hk hodd, binaryPresentation_truncate]

end MIPRE.QLD.PauliCL
end

end

/- MIPRE.Background.QLD.SamplerQueryProgram -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/






section

/-! # The actual uniform Pauli query router

Every input tree is parsed by total programs. Dimension, marginal, linear and
factor queries use the uniform programs on the supplied parameters; the type
table is the fixed twenty-six-element table only.
-/

noncomputable section
namespace MIPRE.QLD.PauliCL.SamplerProgram
open Cost Cost.PolyTimeFun CL CL.Detyping.Program
open Introspection.PauliStageProgram

def dimensionProg : PolyTimeFun Parameters ℕ :=
  unaryToBin.comp (length.comp (factorBits.comp ((PolyTimeFun.id _).pair (const 1))))

theorem dimensionProg_apply (p : Parameters) :
    dimensionProg p = (3 * p.2.2.length + 3) * p.1.length := by
  simp [dimensionProg, factorBits_length]

abbrev RawInput := Parameters × Data

def parsed : PolyTimeFun RawInput Parsed :=
  parse.comp (ap₂ treePair (const (encode (0 : ℕ))) (treeTail.comp snd))
def tag : PolyTimeFun RawInput Tag := typeTag.comp (treeHead.comp snd)
def level : PolyTimeFun RawInput ℕ := pLevel.comp parsed
def inputU : PolyTimeFun RawInput BitStr := pU.comp parsed
def inputY : PolyTimeFun RawInput BitStr := pY.comp parsed

def marginalInput : PolyTimeFun RawInput BinaryInput :=
  fst.pair (tag.pair (level.pair (inputU.pair inputU)))
def linearInput : PolyTimeFun RawInput BinaryInput :=
  fst.pair (tag.pair (level.pair (inputU.pair inputY)))

def query : PolyTimeFun RawInput Data :=
  ite (rawTruthProg.comp snd)
    (ite (ap₂ SAT.ArrayProg.eqNat (pKind.comp parsed) (const 1))
      (encoded.comp (marginalBits.comp marginalInput))
      (ite (ap₂ SAT.ArrayProg.eqNat (pKind.comp parsed) (const 2))
        (encoded.comp (linearBits.comp linearInput))
        (ite (ap₂ SAT.ArrayProg.eqNat (pKind.comp parsed) (const 3))
          (encoded.comp (factorBits.comp (fst.pair level))) (const .nil))))
    (encoded.comp (dimensionProg.comp fst))

theorem parsed_atType (p : Parameters) (T : Ty) (q : Sampler.Query) :
    parsed (p, encode (TypedSampler.Query.atType T q)) =
      (encode (0 : ℕ), q.toTuple.1, q.toTuple.2.1.toBool, q.toTuple.2.2.1,
        q.toTuple.2.2.2.1, q.toTuple.2.2.2.2) := by
  change parse (encode (0, q)) = _
  exact parse_query 0 q

theorem tag_atType (p : Parameters) (T : Ty) (q : Sampler.Query) :
    tag (p, encode (TypedSampler.Query.atType T q)) = programTag T := by
  change typeTag (encode T) = _
  exact typeTag_encode T

theorem query_dimension (p : Parameters) :
    query (p, encode (TypedSampler.Query.dimension : TypedSampler.Query Ty)) =
      encode ((3 * p.2.2.length + 3) * p.1.length) := by
  change encode (dimensionProg p) = _
  rw [dimensionProg_apply]

theorem query_marginal (p : Parameters) (w : Player) (T : Ty) (r : ℕ) (z : BitStr) :
    query (p, encode (TypedSampler.Query.atType T (.marginal w r z))) =
      encode (marginalBits (p, programTag T, r, z, z)) := by
  simp only [query, PolyTimeFun.ite_apply, PolyTimeFun.comp_apply,
    PolyTimeFun.pair_apply, PolyTimeFun.ap₂_apply, PolyTimeFun.const_apply,
    PolyTimeFun.fst_apply, PolyTimeFun.snd_apply, parsed_atType, tag_atType,
    marginalInput, level, inputU, encoded_apply, pKind, pLevel, pU,
    Sampler.Query.toTuple, SAT.ArrayProg.eqNat_apply]
  rfl

theorem query_linear (p : Parameters) (w : Player) (T : Ty) (r : ℕ) (u y : BitStr) :
    query (p, encode (TypedSampler.Query.atType T (.linear w r u y))) =
      encode (linearBits (p, programTag T, r, u, y)) := by
  simp only [query, PolyTimeFun.ite_apply, PolyTimeFun.comp_apply,
    PolyTimeFun.pair_apply, PolyTimeFun.ap₂_apply, PolyTimeFun.const_apply,
    PolyTimeFun.fst_apply, PolyTimeFun.snd_apply, parsed_atType, tag_atType,
    linearInput, level, inputU, inputY, encoded_apply, pKind, pLevel, pU, pY,
    Sampler.Query.toTuple, SAT.ArrayProg.eqNat_apply]
  rfl

theorem query_factor (p : Parameters) (w : Player) (T : Ty) (r : ℕ) (u : BitStr) :
    query (p, encode (TypedSampler.Query.atType T (.factor w r u))) =
      encode (factorBits (p, r)) := by
  simp only [query, PolyTimeFun.ite_apply, PolyTimeFun.comp_apply,
    PolyTimeFun.pair_apply, PolyTimeFun.ap₂_apply, PolyTimeFun.const_apply,
    PolyTimeFun.fst_apply, PolyTimeFun.snd_apply, parsed_atType, level, encoded_apply, pKind, pLevel,
    Sampler.Query.toTuple, SAT.ArrayProg.eqNat_apply]
  rfl

theorem query_runs (p : Parameters) (d : Data) :
    ∃ t ≤ query.timeBound.eval (esize (p, d)),
      query.code.Runs (encode (p, d)) (query (p, d)) t := query.computes (p, d)

end MIPRE.QLD.PauliCL.SamplerProgram
end

end


