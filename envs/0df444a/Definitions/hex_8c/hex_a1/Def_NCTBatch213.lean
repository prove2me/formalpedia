-- Prove2me | Definitions.hex_8c.hex_a1.Def_NCTBatch213
-- name    : NCTBatch213
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:49:32.016909+00:00
-- url     : https://prove2.me/theorems/8ca1c905-63cb-513e-b886-2960d64e60ae
-- title:
--   Totality of the Pauli sampler and the complete game
-- statement:
--   The sampler program returns a valid question on every permitted input. The anchor and measurement families describe the complete and binary games and determine how their sampled questions are related.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Background/Introspection/BinarySampled.lean
--   Companion modules in the same revision include MIPRE.Background.Introspection.PauliSampler, MIPRE.Background.Introspection.PauliSamplerCost, MIPRE.Background.Introspection.PauliSamplerExtension, MIPRE.Background.Introspection.PauliSamplerZero, MIPRE.Background.Introspection.PauliSamplerTotal.

import Definitions.hex_e1.hex_ae.Def_NCTBatch206
import Definitions.hex_78.hex_5d.Def_NCTBatch201
import Definitions.hex_8b.hex_91.Def_NCTBatch198
import Definitions.hex_4d.hex_6a.Def_NCTBatch192
import Definitions.hex_3f.hex_26.Def_NCTBatch185
import Definitions.hex_cf.hex_8d.Def_NCTBatch146
import Definitions.hex_ed.hex_dc.Def_NCTBatch105
import Definitions.hex_1c.hex_96.Def_NCTBatch214
import Definitions.hex_ef.hex_f1.Def_NCTBatch209
import Definitions.hex_89.hex_e5.Def_NCTBatch218
import Definitions.hex_7b.hex_65.Def_NCTBatch086
import Definitions.hex_44.hex_a4.Def_NCTBatch157
import Definitions.hex_b3.hex_7c.Def_NCTBatch075

/- MIPRE.Background.Introspection.PauliSampler -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/





section

/-! # The canonical index-dependent executable Pauli sampler

The field, selector, basis and question dimension are the canonical
index-dependent choices. The sampler program computes these parameters from
the index and calls the uniform query router. Its semantic family uses the
effective Shoup self-dual basis, and all query contracts concern the actual
numbered binary vectors.

This is the canonical positive-index component. The final introspection
compiler must wrap the detyped sampler with a zero-dimensional fallback at
zero index (and zero boundedness parameter) to respect its all-index budget.
-/

noncomputable section
namespace MIPRE.Introspection.PauliSampler
open Cost Cost.Prog Cost.PolyTimeFun CL CL.Detyping.Program SAT
open SourceCompiler PauliSamplerParameters QLD QLD.PauliCL

local instance registerPower_neZero (c lam n : ℕ) : NeZero (registerPower c lam n) :=
  ⟨by have := registerPower_pos c lam n; omega⟩

def dimension (c lam n : ℕ) : ℕ :=
  (3 * registerPower c lam n + 3) * fieldBits c lam n

def presentation (c : ℕ) (hc : 1 ≤ c) (he : Even c) (lam n : ℕ) (T : Ty) :
    CLFun 𝔽₂ (Fin (dimension c lam n)) 3 :=
  ExplicitSeed.binaryPresentation
    (SeedProgram.selector (shoupBinField (fieldBits c lam n) (fieldBits_pos c lam n))
      (selectorBits c lam n) (selectorBits_le_fieldBits hc lam n))
    (shoupSelfDualNormalBasis (fieldBits c lam n) (fieldBits_pos c lam n)
      (fieldBits_odd he lam n)) T

theorem presentation_exactlyOn (c : ℕ) (hc : 1 ≤ c) (he : Even c)
    (lam n : ℕ) (T : Ty) : (presentation c hc he lam n T).ExactlyOn Finset.univ :=
  ExplicitSeed.binaryPresentation_exactlyOn _ _ _

/-- Route the index to parameter generation and retain the complete raw query. -/
def route : PolyTimeFun Data (Bool × Data) :=
  (const true).pair (ap₂ treePair (encoded.comp (readNat.comp treeHead)) treeTail)

def post : PolyTimeFun (Data × Data) Data := ap₂ treePair snd fst

def prog (c lam : ℕ) : Prog :=
  .let_ (routeOneCall route (hardcode (PauliSamplerParameters.prog c) (encode lam)) post)
    QLD.PauliCL.SamplerProgram.query.code

theorem prog_closed (c lam : ℕ) : (prog c lam).WellScoped 1 :=
  ⟨routeOneCall_closed route (hardcode_wellScoped (PauliSamplerParameters.prog_closed c) _) post,
    QLD.PauliCL.SamplerProgram.query.closed.mono (by omega) _⟩

theorem prog_runs (c lam n : ℕ) (d : Data) : ∃ time,
    (prog c lam).Runs (.cons (encode n) d)
      (QLD.PauliCL.SamplerProgram.query (parameters c lam n, d)) time := by
  obtain ⟨t₁, h₁⟩ := PauliSamplerParameters.prog_runs c lam n
  have h₂ := hardcode_time (PauliSamplerParameters.prog_closed c) h₁
  obtain ⟨t₃, h₃⟩ := routeOneCall_indirect route
    (hardcode_wellScoped (PauliSamplerParameters.prog_closed c) _) post
    (.cons (encode n) d) (encode n) d (encode (parameters c lam n)) _
    (by simp [route, readNat_encode]) h₂
  have hout : post (d, encode (parameters c lam n)) =
      encode (parameters c lam n, d) := rfl
  rw [hout] at h₃
  obtain ⟨t₄, _, h₄⟩ := QLD.PauliCL.SamplerProgram.query.computes (parameters c lam n, d)
  exact ⟨_, Eval.let_ h₃
    (Eval.append_of_wellScoped h₄ QLD.PauliCL.SamplerProgram.query.closed _)⟩

theorem prog_halts (c lam n : ℕ) (d : Data) :
    Halts (prog c lam) (.cons (encode n) d) := by
  obtain ⟨t, ht⟩ := prog_runs c lam n d
  exact ⟨_, t, ht⟩

set_option backward.isDefEq.respectTransparency false in
theorem query_marginal (c : ℕ) (hc : 1 ≤ c) (he : Even c)
    (lam n : ℕ) (w : Player) (T : Ty) (r : ℕ) (z : BitStr)
    (hr1 : 1 ≤ r) (hr3 : r ≤ 3) (hz : z.length = dimension c lam n) :
    QLD.PauliCL.SamplerProgram.query
      (parameters c lam n, encode (TypedSampler.Query.atType T (.marginal w r z))) =
      encode (toBits (((presentation c hc he lam n T).truncate r).eval
        (ofBits (dimension c lam n) z))) := by
  rw [QLD.PauliCL.SamplerProgram.query_marginal]
  let b := shoupSelfDualNormalBasis (fieldBits c lam n) (fieldBits_pos c lam n)
    (fieldBits_odd he lam n)
  let x := (binaryVectorEquiv (m := 2 ^ selectorBits c lam n) b).symm
    (ofBits (dimension c lam n) z)
  have hx : toBits (binaryVectorEquiv b x) = z := by
    exact (congrArg CL.toBits ((binaryVectorEquiv b).apply_symm_apply _)).trans (toBits_ofBits hz)
  have hxe : binaryVectorEquiv b x = ofBits (dimension c lam n) z :=
    (binaryVectorEquiv b).apply_symm_apply _
  have h := marginalBits_correct (fieldBits c lam n) (fieldBits_pos c lam n)
    (fieldBits_odd he lam n) (selectorBits c lam n)
    (selectorBits_le_fieldBits hc lam n) T r hr1 hr3 x x
  dsimp only [b] at hx hxe
  rw [hx, hxe] at h
  apply congrArg encode
  simpa only [parameters, presentation, registerPower_eq] using h

set_option backward.isDefEq.respectTransparency false in
theorem query_linear (c : ℕ) (hc : 1 ≤ c) (he : Even c)
    (lam n : ℕ) (w : Player) (T : Ty) (r : ℕ) (u y : BitStr)
    (hr1 : 1 ≤ r) (hr3 : r ≤ 3)
    (hu : u.length = dimension c lam n) (hy : y.length = dimension c lam n) :
    QLD.PauliCL.SamplerProgram.query
      (parameters c lam n, encode (TypedSampler.Query.atType T (.linear w r u y))) =
      encode (toBits ((presentation c hc he lam n T).mapOfPrefix (r - 1)
        (ofBits (dimension c lam n) u) (ofBits (dimension c lam n) y))) := by
  rw [QLD.PauliCL.SamplerProgram.query_linear]
  let b := shoupSelfDualNormalBasis (fieldBits c lam n) (fieldBits_pos c lam n)
    (fieldBits_odd he lam n)
  let v := (binaryVectorEquiv (m := 2 ^ selectorBits c lam n) b).symm
    (ofBits (dimension c lam n) u)
  let x := (binaryVectorEquiv (m := 2 ^ selectorBits c lam n) b).symm
    (ofBits (dimension c lam n) y)
  have hv : toBits (binaryVectorEquiv b v) = u := by
    exact (congrArg CL.toBits ((binaryVectorEquiv b).apply_symm_apply _)).trans (toBits_ofBits hu)
  have hx : toBits (binaryVectorEquiv b x) = y := by
    exact (congrArg CL.toBits ((binaryVectorEquiv b).apply_symm_apply _)).trans (toBits_ofBits hy)
  have hve : binaryVectorEquiv b v = ofBits (dimension c lam n) u :=
    (binaryVectorEquiv b).apply_symm_apply _
  have hxe : binaryVectorEquiv b x = ofBits (dimension c lam n) y :=
    (binaryVectorEquiv b).apply_symm_apply _
  have h := linearBits_correct (fieldBits c lam n) (fieldBits_pos c lam n)
    (fieldBits_odd he lam n) (selectorBits c lam n)
    (selectorBits_le_fieldBits hc lam n) T r hr1 hr3 v x
  dsimp only [b] at hv hx hve hxe
  rw [hv, hx, hve, hxe] at h
  apply congrArg encode
  convert h using 1 <;> rfl

theorem query_factor (c : ℕ) (hc : 1 ≤ c) (he : Even c)
    (lam n : ℕ) (w : Player) (T : Ty) (r : ℕ) (u : BitStr)
    (hr1 : 1 ≤ r) (hr3 : r ≤ 3) :
    QLD.PauliCL.SamplerProgram.query
      (parameters c lam n, encode (TypedSampler.Query.atType T (.factor w r u))) =
      encode (indicatorBits ((presentation c hc he lam n T).factorOfPrefix (r - 1)
        (ofBits (dimension c lam n) u))) := by
  rw [QLD.PauliCL.SamplerProgram.query_factor]
  apply congrArg encode
  exact factorBits_correct _ _ T (selectorBits c lam n) r hr1 hr3 _

/-- The actual uniform three-level Pauli sampler at canonical parameters. -/
def sampler (c : ℕ) (hc : 1 ≤ c) (he : Even c) (lam : ℕ) : TypedSampler 3 Ty where
  prog := prog c lam
  closed := prog_closed c lam
  dim := dimension c lam
  cl n _ := presentation c hc he lam n
  cl_exactlyOn n _ := presentation_exactlyOn c hc he lam n
  runs_dimension n := by
    obtain ⟨time, ht⟩ := prog_runs c lam n (encode (TypedSampler.Query.dimension : TypedSampler.Query Ty))
    rw [QLD.PauliCL.SamplerProgram.query_dimension] at ht
    exact ⟨time, by simpa only [parameters, length_unary, dimension, encode_prod] using ht⟩
  runs_marginal n w T r z hr1 hr3 hz := by
    obtain ⟨time, ht⟩ := prog_runs c lam n
      (encode (TypedSampler.Query.atType T (.marginal w r z)))
    exact ⟨time, by rw [query_marginal c hc he lam n w T r z hr1 hr3 hz] at ht; exact ht⟩
  runs_linear n w T r u y hr1 hr3 hu hy := by
    have huLen : u.length = dimension c lam n := by
      obtain ⟨x, rfl⟩ := hu
      exact length_toBits _
    obtain ⟨time, ht⟩ := prog_runs c lam n
      (encode (TypedSampler.Query.atType T (.linear w r u y)))
    exact ⟨time, by rw [query_linear c hc he lam n w T r u y hr1 hr3 huLen hy] at ht; exact ht⟩
  runs_factor n w T r u hr1 hr3 _ := by
    obtain ⟨time, ht⟩ := prog_runs c lam n
      (encode (TypedSampler.Query.atType T (.factor w r u)))
    exact ⟨time, by rw [query_factor c hc he lam n w T r u hr1 hr3] at ht; exact ht⟩
  halts := prog_halts c lam

/-- The compiler copies only the binary encoding of the boundedness parameter. -/
def compiler (c : ℕ) : PolyTimeFun ℕ Prog :=
  ClockSimulation.codeLet.comp
    (((ClockSimulation.codeRoute route post).comp
      ((PolyTimeFun.smn ℕ).comp ((const (PauliSamplerParameters.prog c)).pair (PolyTimeFun.id ℕ)))).pair
        (const QLD.PauliCL.SamplerProgram.query.code))

end MIPRE.Introspection.PauliSampler
end

end

/- MIPRE.Background.Introspection.PauliSamplerCost -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Polynomial query time of the canonical Pauli sampler

The query degree is independent of the index and of the boundedness
parameter. The coefficient includes the explicit canonical-parameter cost;
no halting or complexity assumption on a supplied program is used.
-/

noncomputable section
namespace MIPRE.Introspection.PauliSampler
open Cost Cost.Prog Cost.PolyTimeFun CL CL.Detyping.Program Polynomial
open PauliSamplerParameters

def costPolynomial (c lam n : ℕ) : Polynomial ℕ :=
  let s := esize (parameters c lam n)
  let p := PauliSamplerParameters.cost c lam n + esize lam + esize n + 3
  route.timeBound.comp (X + Polynomial.C (esize n + 1)) +
    Polynomial.C (3 * esize n + s + p + 19) +
    Polynomial.C 3 * X + post.timeBound.comp (X + Polynomial.C (s + 1)) +
    QLD.PauliCL.SamplerProgram.query.timeBound.comp (X + Polynomial.C (s + 1))

def degree : ℕ := max route.timeBound.natDegree
  (max post.timeBound.natDegree (max QLD.PauliCL.SamplerProgram.query.timeBound.natDegree 1))

theorem shifted_degree (P : Polynomial ℕ) (a : ℕ) :
    (P.comp (X + Polynomial.C a)).natDegree ≤ P.natDegree := by
  have h : (X + Polynomial.C a : Polynomial ℕ).natDegree ≤ 1 :=
    natDegree_add_le_of_degree_le (by simp) (by simp)
  exact natDegree_comp_le.trans ((Nat.mul_le_mul_left _ h).trans (by simp))

theorem costPolynomial_degree (c lam n : ℕ) :
    (costPolynomial c lam n).natDegree ≤ degree := by
  have hR : route.timeBound.natDegree ≤ degree := le_max_left _ _
  have hP : post.timeBound.natDegree ≤ degree :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hQ : QLD.PauliCL.SamplerProgram.query.timeBound.natDegree ≤ degree :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have h1 : 1 ≤ degree :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  unfold costPolynomial
  apply natDegree_add_le_of_degree_le
  · apply natDegree_add_le_of_degree_le
    · apply natDegree_add_le_of_degree_le
      · exact natDegree_add_le_of_degree_le ((shifted_degree _ _).trans hR)
          (by simp only [natDegree_C]; exact Nat.zero_le _)
      · exact (natDegree_C_mul_le _ _).trans (by simpa using h1)
    · exact (shifted_degree _ _).trans hP
  · exact (shifted_degree _ _).trans hQ

theorem prog_runs_cost (c lam n : ℕ) (d : Data) :
    ∃ time ≤ (costPolynomial c lam n).eval d.size,
      (prog c lam).Runs (.cons (encode n) d)
        (QLD.PauliCL.SamplerProgram.query (parameters c lam n, d)) time := by
  obtain ⟨t₁, ht₁, h₁⟩ := PauliSamplerParameters.prog_runs_cost c lam n
  have h₂ := hardcode_time (PauliSamplerParameters.prog_closed c) h₁
  obtain ⟨t₃, ht₃, h₃⟩ := routeOneCall_indirect_cost route
    (hardcode_wellScoped (PauliSamplerParameters.prog_closed c) _) post
    (.cons (encode n) d) (encode n) d (encode (parameters c lam n)) _
    (by simp [route, readNat_encode]) h₂
  have hout : post (d, encode (parameters c lam n)) =
      encode (parameters c lam n, d) := rfl
  rw [hout] at h₃
  obtain ⟨t₄, ht₄, h₄⟩ := QLD.PauliCL.SamplerProgram.query.computes (parameters c lam n, d)
  refine ⟨_, ?_, Eval.let_ h₃
    (Eval.append_of_wellScoped h₄ QLD.PauliCL.SamplerProgram.query.closed _)⟩
  simp only [costPolynomial, eval_add, eval_mul, eval_C, eval_X, eval_comp]
  simp only [Data.size_cons] at ht₃
  simp only [esize_prod, esize_data] at ht₄
  change t₃ ≤ route.timeBound.eval (esize n + d.size + 1) + 3 * esize n +
    3 * d.size + esize (parameters c lam n) + (t₁ + esize lam + esize n + 3) +
    post.timeBound.eval (d.size + esize (parameters c lam n) + 1) + 18 at ht₃
  have hR : esize n + d.size + 1 = d.size + (esize n + 1) := by omega
  have hP : d.size + esize (parameters c lam n) + 1 =
      d.size + (esize (parameters c lam n) + 1) := by omega
  have hQ : esize (parameters c lam n) + d.size + 1 =
      d.size + (esize (parameters c lam n) + 1) := by omega
  rw [hR, hP] at ht₃
  rw [hQ] at ht₄
  omega

def coefficient (c lam n : ℕ) : ℕ :=
  let P := costPolynomial c lam n
  ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i

theorem sampler_timeBoundAt (c : ℕ) (hc : 1 ≤ c) (he : Even c) (lam n : ℕ) :
    (sampler c hc he lam).TimeBoundAt n (coefficient c lam n) degree := by
  intro d
  obtain ⟨t, ht, hr⟩ := prog_runs_cost c lam n d
  refine ⟨_, t, ht.trans ?_, hr⟩
  apply (polynomial_eval_mono _ (Nat.le_succ d.size)).trans
  apply (polynomial_eval_le_sum_coeff_mul_pow _ (by omega)).trans
  exact Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by omega) (costPolynomial_degree c lam n))

theorem coefficient_eq_eval_one (c lam n : ℕ) :
    coefficient c lam n = (costPolynomial c lam n).eval 1 := by
  simp only [coefficient, eval_eq_sum_range, one_pow, mul_one]

/-- A polynomial majorant uniform in both the boundedness parameter and index. -/
def coefficientMajorant (c v : ℕ) : ℕ :=
  let s := 6 * widthBound c v + 5
  let e := 4 * v + 1
  route.timeBound.eval (1 + (e + 1)) +
    (3 * e + s + (costMajorant c v + e + e + 3) + 19) + 3 +
    post.timeBound.eval (1 + (s + 1)) +
    QLD.PauliCL.SamplerProgram.query.timeBound.eval (1 + (s + 1))

theorem coefficient_le_majorant {c lam n v : ℕ} (hc : 1 ≤ c)
    (hl : lam ≤ v) (hn : n ≤ v) (hu : lam * n ≤ v) :
    coefficient c lam n ≤ coefficientMajorant c v := by
  have hs := parameters_size_le hc hu
  have ht := cost_le_majorant hc hl hn hu
  have hel : esize lam ≤ 4 * v + 1 := (esize_nat_le lam).trans (by
    have h := (Nat.size_le.mpr Nat.lt_two_pow_self : lam.size ≤ lam)
    omega)
  have hen : esize n ≤ 4 * v + 1 := (esize_nat_le n).trans (by
    have h := (Nat.size_le.mpr Nat.lt_two_pow_self : n.size ≤ n)
    omega)
  have hR := polynomial_eval_mono route.timeBound
    (show 1 + (esize n + 1) ≤ 1 + ((4 * v + 1) + 1) by omega)
  have hP := polynomial_eval_mono post.timeBound
    (show 1 + (esize (parameters c lam n) + 1) ≤
      1 + ((6 * widthBound c v + 5) + 1) by omega)
  have hQ := polynomial_eval_mono QLD.PauliCL.SamplerProgram.query.timeBound
    (show 1 + (esize (parameters c lam n) + 1) ≤
      1 + ((6 * widthBound c v + 5) + 1) by omega)
  rw [coefficient_eq_eval_one]
  simp only [costPolynomial, eval_add, eval_mul, eval_C, eval_X, eval_comp, mul_one]
  dsimp only [coefficientMajorant]
  omega

theorem coefficientMajorant_polyBounded (c : ℕ) : PolyBounded (coefficientMajorant c) := by
  unfold coefficientMajorant widthBound
  repeat' first
    | exact costMajorant_polyBounded c
    | apply PolyBounded.add
    | apply PolyBounded.mul
    | apply PolyBounded.eval
    | apply PolyBounded.const
    | exact PolyBounded.id

def dimensionMajorant (c v : ℕ) : ℕ :=
  (3 * widthBound c v + 3) * widthBound c v

theorem dimension_le_majorant {c lam n v : ℕ} (hc : 1 ≤ c) (hu : lam * n ≤ v) :
    dimension c lam n ≤ dimensionMajorant c v := by
  obtain ⟨hk, _, hm⟩ := parameters_le_widthBound hc hu
  unfold dimension dimensionMajorant
  gcongr

theorem dimensionMajorant_polyBounded (c : ℕ) : PolyBounded (dimensionMajorant c) := by
  unfold dimensionMajorant widthBound
  repeat' first
    | apply PolyBounded.add
    | apply PolyBounded.mul
    | apply PolyBounded.const
    | exact PolyBounded.id

end MIPRE.Introspection.PauliSampler
end

end

/- MIPRE.Background.Introspection.PauliSamplerExtension -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # The executable five-level introspection sampler

The canonical Pauli sampler extends to all introspection types and is then
detyped along the actual type graph. The program is uniformly compiled from
the binary boundedness parameter. Its positive-index budget includes both
routers and the graph register; the final verifier handles zero separately.
-/

noncomputable section
namespace MIPRE.Introspection.PauliSampler
open Cost Cost.Prog Cost.PolyTimeFun CL Polynomial
open PauliSamplerParameters

abbrev graph (ℓ : ℕ) :=
  TypeGraph.Adj (ℓ := ℓ) QLD.adj (.pauli .X) (.pauli .Z)

def fullSampler (c : ℕ) (hc : 1 ≤ c) (he : Even c) (ℓ lam : ℕ) : CL.Sampler 5 :=
  Introspection.detypedSampler QLD.adj (.pauli .X) (.pauli .Z) ℓ (sampler c hc he lam)

theorem fullSampler_dim (c : ℕ) (hc : 1 ≤ c) (he : Even c) (ℓ lam n : ℕ) :
    (fullSampler c hc he ℓ lam).dim n =
      4 * (Fintype.card QLD.Ty + 2 * ℓ + 6) + dimension c lam n :=
  Introspection.detypedSampler_dim _ _ _ _ _ _

def fullCompiler (c ℓ : ℕ) : PolyTimeFun ℕ Prog :=
  (ClockSimulation.codeRoute (CL.Detyping.Program.route (graph ℓ))
    (CL.Detyping.Program.post (CL.Detyping.graphDim (QuestionType QLD.Ty ℓ)))).comp
      ((ClockSimulation.codeRoute Introspection.SamplerProgram.route
        Introspection.SamplerProgram.post).comp (compiler c))

theorem fullCompiler_apply (c : ℕ) (hc : 1 ≤ c) (he : Even c) (ℓ lam : ℕ) :
    fullCompiler c ℓ lam = (fullSampler c hc he ℓ lam).prog := rfl

def fullDegree (ℓ : ℕ) : ℕ :=
  CL.Detyping.samplerDegree (graph ℓ) (Introspection.typedSamplerDegree degree)

def fullCoefficient (c ℓ lam n : ℕ) : ℕ :=
  CL.Detyping.samplerCoefficient (graph ℓ) n
    (Introspection.typedSamplerCoefficient n (coefficient c lam n) degree)
    (Introspection.typedSamplerDegree degree)

theorem fullSampler_timeBoundAt (c : ℕ) (hc : 1 ≤ c) (he : Even c) (ℓ lam n : ℕ) :
    (fullSampler c hc he ℓ lam).TimeBoundAt n (fullCoefficient c ℓ lam n) (fullDegree ℓ) :=
  CL.Detyping.sampler_timeBoundAt_uniform_degree (graph ℓ)
    (Introspection.typedSampler ℓ (sampler c hc he lam)) (by decide) n
    (Introspection.typedSamplerCoefficient n (coefficient c lam n) degree)
    (Introspection.typedSamplerDegree degree)
    (Introspection.typedSampler_timeBoundAt ℓ (sampler c hc he lam) n
      (coefficient c lam n) degree (sampler_timeBoundAt c hc he lam n))

theorem routeCost_eval_mono (r : PolyTimeFun Data (Bool × Data))
    (p : PolyTimeFun (Data × Data) Data) (k : ℕ) {B B' x x' : ℕ}
    (hB : B ≤ B') (hx : x ≤ x') :
    (routeCost r p B k).eval x ≤ (routeCost r p B' k).eval x' := by
  have hR := polynomial_eval_mono r.timeBound hx
  have hF : B * (r.timeBound.eval x + 1) ^ k ≤
      B' * (r.timeBound.eval x' + 1) ^ k := by gcongr
  have hP := polynomial_eval_mono p.timeBound (show
    r.timeBound.eval x + B * (r.timeBound.eval x + 1) ^ k + 1 ≤
      r.timeBound.eval x' + B' * (r.timeBound.eval x' + 1) ^ k + 1 by omega)
  simp only [routeCost, eval_mul, eval_add, eval_C, eval_pow, eval_one, eval_comp]
  omega

theorem routeCost_polyBounded (r : PolyTimeFun Data (Bool × Data))
    (p : PolyTimeFun (Data × Data) Data) (k : ℕ) {B : ℕ → ℕ} (hB : PolyBounded B) :
    PolyBounded (fun v => (routeCost r p (B v) k).eval (4 * v + 3)) := by
  simp only [routeCost, eval_mul, eval_add, eval_C, eval_pow, eval_one, eval_comp]
  repeat' first
    | exact hB
    | apply PolyBounded.add
    | apply PolyBounded.mul
    | apply PolyBounded.pow
    | apply PolyBounded.eval
    | apply PolyBounded.const
    | exact PolyBounded.id

def typedMajorant (c v : ℕ) : ℕ :=
  (routeCost Introspection.SamplerProgram.route Introspection.SamplerProgram.post
    (coefficientMajorant c v) degree).eval (4 * v + 3)

def fullMajorant (c ℓ v : ℕ) : ℕ :=
  (routeCost (CL.Detyping.Program.route (graph ℓ))
    (CL.Detyping.Program.post (CL.Detyping.graphDim (QuestionType QLD.Ty ℓ)))
    (typedMajorant c v) (Introspection.typedSamplerDegree degree)).eval (4 * v + 3)

theorem fullMajorant_polyBounded (c ℓ : ℕ) : PolyBounded (fullMajorant c ℓ) :=
  routeCost_polyBounded _ _ _
    (routeCost_polyBounded _ _ _ (coefficientMajorant_polyBounded c))

theorem sum_coeff_eq_eval_one (P : Polynomial ℕ) :
    (∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i) = P.eval 1 := by
  simp only [eval_eq_sum_range, one_pow, mul_one]

theorem fullCoefficient_le_majorant {c ℓ lam n v : ℕ} (hc : 1 ≤ c)
    (hl : lam ≤ v) (hn : n ≤ v) (hu : lam * n ≤ v) :
    fullCoefficient c ℓ lam n ≤ fullMajorant c ℓ v := by
  have hnsize : esize n + 2 ≤ 4 * v + 3 := by
    have he := esize_nat_le n
    have hs := (Nat.size_le.mpr Nat.lt_two_pow_self : n.size ≤ n)
    omega
  have hc' := coefficient_le_majorant hc hl hn hu
  have ht : Introspection.typedSamplerCoefficient n (coefficient c lam n) degree ≤
      typedMajorant c v := by
    have he : Introspection.typedSamplerCoefficient n (coefficient c lam n) degree =
        (routeCost Introspection.SamplerProgram.route Introspection.SamplerProgram.post
          (coefficient c lam n) degree).eval (esize n + 2) := by
      simp only [Introspection.typedSamplerCoefficient, Introspection.typedSamplerCost]
      rw [sum_coeff_eq_eval_one]
      simp only [eval_comp, eval_add, eval_X, eval_C]
      congr 1
      omega
    rw [he]
    exact routeCost_eval_mono _ _ _ hc' hnsize
  have he : fullCoefficient c ℓ lam n =
      (routeCost (CL.Detyping.Program.route (graph ℓ))
        (CL.Detyping.Program.post (CL.Detyping.graphDim (QuestionType QLD.Ty ℓ)))
        (Introspection.typedSamplerCoefficient n (coefficient c lam n) degree)
        (Introspection.typedSamplerDegree degree)).eval (esize n + 2) := by
    simp only [fullCoefficient, CL.Detyping.samplerCoefficient, CL.Detyping.samplerCost]
    rw [sum_coeff_eq_eval_one]
    simp only [eval_comp, eval_add, eval_X, eval_C]
    congr 1
    omega
  rw [he]
  exact routeCost_eval_mono _ _ _ ht hnsize

/-- Both routers preserve the single uniform positive-index budget. -/
theorem fullSampler_uniform_bound (c : ℕ) (hc : 1 ≤ c) (he : Even c) (ℓ : ℕ) :
    ∃ C, ∀ lam n, 1 ≤ lam → 1 ≤ n →
      (fullSampler c hc he ℓ lam).TimeBoundAt n ((lam * n + 1) ^ C) C ∧
      (fullSampler c hc he ℓ lam).dim n ≤ (lam * n + 1) ^ C := by
  obtain ⟨D, hD⟩ := ((fullMajorant_polyBounded c ℓ).add
    ((PolyBounded.const (4 * (Fintype.card QLD.Ty + 2 * ℓ + 6))).add
      (dimensionMajorant_polyBounded c))).exists_le_pow
  refine ⟨max D (fullDegree ℓ), fun lam n hl hn => ?_⟩
  have hlv : lam ≤ lam * n + 1 := by nlinarith
  have hnv : n ≤ lam * n + 1 := by nlinarith
  have hv : 2 ≤ lam * n + 1 := by nlinarith
  have hb := hD (lam * n + 1) hv
  have hp : (lam * n + 1) ^ D ≤ (lam * n + 1) ^ max D (fullDegree ℓ) :=
    Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have hcoef := fullCoefficient_le_majorant (ℓ := ℓ) hc hlv hnv (Nat.le_succ (lam * n))
  have hdim := dimension_le_majorant hc (show lam * n ≤ lam * n + 1 by omega)
  constructor
  · exact (fullSampler_timeBoundAt c hc he ℓ lam n).mono (by omega) (le_max_right _ _)
  · rw [fullSampler_dim]
    omega

end MIPRE.Introspection.PauliSampler
end

end

/- MIPRE.Background.Introspection.PauliSamplerZero -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # A zero-dimensional sampler at the exceptional index

The branch inspects the index in place. At zero it returns the empty answer
without copying the query or reading the underlying sampler description.
-/

noncomputable section
namespace MIPRE.Introspection.ZeroIndexSampler
open Cost Cost.Prog Cost.PolyTimeFun CL

def emptySampler (ℓ : ℕ) : CL.Sampler ℓ where
  prog := .nil
  closed := trivial
  dim := fun _ => 0
  cl := fun _ _ => CLFun.zeroOn Finset.univ ℓ
  cl_exactlyOn := fun _ _ => CLFun.zeroOn_exactlyOn _ _ (by intro _; simp)
  runs_dimension := fun n => ⟨1, Eval.nil _⟩
  runs_marginal := by
    intro n w j z _ _ _
    exact ⟨1, Eval.nil _⟩
  runs_linear := by
    intro n w j u y _ _ _ _
    exact ⟨1, Eval.nil _⟩
  runs_factor := by
    intro n w j u _ _ _
    exact ⟨1, Eval.nil _⟩
  halts := fun _ _ => ⟨.nil, 1, Eval.nil _⟩

theorem emptySampler_timeBound (ℓ n : ℕ) : (emptySampler ℓ).TimeBoundAt n 1 0 := by
  intro d
  exact ⟨.nil, 1, by simp, Eval.nil _⟩

def wrap (p : Prog) : Prog := .elim 0 .nil (.elim 0 .nil (callVar 4 p))

theorem wrap_closed {p : Prog} (hp : p.WellScoped 1) : (wrap p).WellScoped 1 :=
  ⟨by decide, trivial, by decide, trivial, callVar_wellScoped (by decide) hp⟩

theorem wrap_zero (p : Prog) (d : Data) :
    (wrap p).Runs (.cons (encode (0 : ℕ)) d) .nil 3 :=
  Eval.elim_cons (by rfl) (Eval.elim_nil (by rfl) (Eval.nil _))

theorem wrap_positive {p : Prog} (hp : p.WellScoped 1) {n : ℕ} (hn : n ≠ 0)
    (d r : Data) (t : ℕ) (hr : p.Runs (.cons (encode n) d) r t) :
    (wrap p).Runs (.cons (encode n) d) r ((.cons (encode n) d : Data).size + t + 4) := by
  have he : encode n ≠ Data.nil := by
    intro h
    apply hn
    exact encode_injective (show encode n = encode (0 : ℕ) from h)
  cases henc : encode n with
  | nil => exact (he henc).elim
  | cons a b =>
    have hcall := callVar_eval (env := [a,b,encode n,d,Data.cons (encode n) d])
      (i := 4) hp (by rfl) hr
    have hrun := Eval.elim_cons (env := [Data.cons (encode n) d]) (i := 0)
      (n := Prog.nil) (by rfl)
      (Eval.elim_cons (i := 0) (n := Prog.nil) (by exact henc) hcall)
    have ht : (Data.cons (encode n) d).size + 1 + t + 1 + 1 + 1 =
        (Data.cons (encode n) d).size + t + 4 := by omega
    rw [ht] at hrun
    simpa only [wrap, Prog.Runs, henc] using hrun

def compiler : PolyTimeFun Prog Prog :=
  ap₂ ClockSimulation.codeElim (const Prog.nil)
    (ap₂ ClockSimulation.codeElim (const Prog.nil) (ClockSimulation.codeCall 4))

@[simp] theorem compiler_apply (p : Prog) : compiler p = wrap p := rfl

def chosen {ℓ : ℕ} (S : CL.Sampler ℓ) (n : ℕ) : CL.Sampler ℓ :=
  if n = 0 then emptySampler ℓ else S

theorem wrap_chosen {ℓ : ℕ} (S : CL.Sampler ℓ) (n : ℕ) (d r : Data) (t : ℕ)
    (h : (chosen S n).prog.Runs (.cons (encode n) d) r t) :
    ∃ s, (wrap S.prog).Runs (.cons (encode n) d) r s := by
  by_cases hn : n = 0
  · subst n
    have he := h.deterministic (show (chosen S 0).prog.Runs
      (.cons (encode (0 : ℕ)) d) .nil 1 from Eval.nil _)
    rw [he.1]
    exact ⟨3, wrap_zero S.prog d⟩
  · have hr : S.prog.Runs (.cons (encode n) d) r t := by simpa [chosen, hn] using h
    exact ⟨_, wrap_positive S.closed hn d r t hr⟩

def atZero {ℓ : ℕ} (S : CL.Sampler ℓ) : CL.Sampler ℓ where
  prog := wrap S.prog
  closed := wrap_closed S.closed
  dim := fun n => (chosen S n).dim n
  cl := fun n w => (chosen S n).cl n w
  cl_exactlyOn := fun n w => (chosen S n).cl_exactlyOn n w
  runs_dimension := fun n => by
    obtain ⟨t, ht⟩ := (chosen S n).runs_dimension n
    exact wrap_chosen S n _ _ t ht
  runs_marginal := fun n w j z hj hℓ hz => by
    obtain ⟨t, ht⟩ := (chosen S n).runs_marginal n w j z hj hℓ hz
    exact wrap_chosen S n _ _ t ht
  runs_linear := fun n w j u y hj hℓ hu hy => by
    obtain ⟨t, ht⟩ := (chosen S n).runs_linear n w j u y hj hℓ hu hy
    exact wrap_chosen S n _ _ t ht
  runs_factor := fun n w j u hj hℓ hu => by
    obtain ⟨t, ht⟩ := (chosen S n).runs_factor n w j u hj hℓ hu
    exact wrap_chosen S n _ _ t ht
  halts := fun n d => by
    obtain ⟨r, t, ht⟩ := (chosen S n).halts n d
    obtain ⟨s, hs⟩ := wrap_chosen S n d r t ht
    exact ⟨r, s, hs⟩

@[simp] theorem atZero_dim_zero {ℓ : ℕ} (S : CL.Sampler ℓ) : (atZero S).dim 0 = 0 := rfl

theorem atZero_dim_pos {ℓ n : ℕ} (S : CL.Sampler ℓ) (hn : n ≠ 0) :
    (atZero S).dim n = S.dim n := by simp [atZero, chosen, hn]

theorem atZero_cl_pos {ℓ n : ℕ} (S : CL.Sampler ℓ) (hn : n ≠ 0) (w : Player) :
    HEq ((atZero S).cl n w) (S.cl n w) := by
  change HEq ((chosen S n).cl n w) (S.cl n w)
  have hc : chosen S n = S := by simp [chosen, hn]
  have he (A B : CL.Sampler ℓ) (h : A = B) : HEq (A.cl n w) (B.cl n w) := by
    subst B
    rfl
  exact he _ _ hc

theorem atZero_timeBound_zero {ℓ : ℕ} (S : CL.Sampler ℓ) :
    (atZero S).TimeBoundAt 0 1 2 := by
  intro d
  refine ⟨.nil, 3, ?_, wrap_zero S.prog d⟩
  have hd := d.size_pos
  simp only [one_mul]
  nlinarith

/-- The positive branch only copies the original input once before running the sampler. -/
theorem atZero_timeBound_pos {ℓ n B k : ℕ} (S : CL.Sampler ℓ) (hn : n ≠ 0)
    (h : S.TimeBoundAt n B k) :
    (atZero S).TimeBoundAt n (B + esize n + 5) (max k 1) := by
  intro d
  obtain ⟨r, t, ht, hr⟩ := h d
  refine ⟨r, (Data.cons (encode n) d).size + t + 4, ?_,
    wrap_positive S.closed hn d r t hr⟩
  have hp : (d.size + 1) ^ k ≤ (d.size + 1) ^ max k 1 :=
    Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have hq : d.size + 1 ≤ (d.size + 1) ^ max k 1 := by
    simpa only [pow_one] using
      (Nat.pow_le_pow_right (show 1 ≤ d.size + 1 by omega) (le_max_right k 1))
  have hone : 1 ≤ (d.size + 1) ^ max k 1 := by omega
  have ht' : t ≤ B * (d.size + 1) ^ max k 1 :=
    ht.trans (Nat.mul_le_mul_left _ hp)
  change esize n + d.size + 1 + t + 4 ≤ _
  nlinarith

end MIPRE.Introspection.ZeroIndexSampler
end

end

/- MIPRE.Background.Introspection.PauliSamplerTotal -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # The uniformly bounded sampler at every index

The positive-index sampler is unchanged. The exceptional branches have no
question coordinates and execute without inspecting the source description.
-/

noncomputable section
namespace MIPRE.Introspection.PauliSampler
open Cost Cost.Prog Cost.PolyTimeFun CL

def finalSampler (c : ℕ) (hc : 1 ≤ c) (he : Even c) (ℓ lam : ℕ) : CL.Sampler 5 :=
  if lam = 0 then ZeroIndexSampler.emptySampler 5
  else ZeroIndexSampler.atZero (fullSampler c hc he ℓ lam)

def finalCompiler (c ℓ : ℕ) : PolyTimeFun ℕ Prog :=
  Cost.PolyTimeFun.ite
    (SAT.ArrayProg.eqNat.comp ((Cost.PolyTimeFun.id ℕ).pair (const 0)))
    (const Prog.nil) (ZeroIndexSampler.compiler.comp (fullCompiler c ℓ))

theorem finalCompiler_apply (c : ℕ) (hc : 1 ≤ c) (he : Even c) (ℓ lam : ℕ) :
    finalCompiler c ℓ lam = (finalSampler c hc he ℓ lam).prog := by
  by_cases hl : lam = 0 <;>
    simp [finalCompiler, finalSampler, hl, ZeroIndexSampler.emptySampler,
      ZeroIndexSampler.atZero, fullCompiler_apply c hc he]

@[simp] theorem finalSampler_dim_lam_zero (c : ℕ) (hc : 1 ≤ c) (he : Even c) (ℓ n : ℕ) :
    (finalSampler c hc he ℓ 0).dim n = 0 := rfl

@[simp] theorem finalSampler_dim_index_zero (c : ℕ) (hc : 1 ≤ c) (he : Even c) (ℓ lam : ℕ) :
    (finalSampler c hc he ℓ lam).dim 0 = 0 := by
  by_cases hl : lam = 0 <;> simp [finalSampler, hl, ZeroIndexSampler.emptySampler]

theorem finalSampler_dim_zero (c : ℕ) (hc : 1 ≤ c) (he : Even c) (ℓ lam n : ℕ)
    (h : lam * n = 0) : (finalSampler c hc he ℓ lam).dim n = 0 := by
  rcases Nat.mul_eq_zero.mp h with hl | hn
  · subst lam; exact finalSampler_dim_lam_zero c hc he ℓ n
  · subst n; exact finalSampler_dim_index_zero c hc he ℓ lam

theorem finalSampler_dim_pos (c : ℕ) (hc : 1 ≤ c) (he : Even c) (ℓ lam n : ℕ)
    (hl : lam ≠ 0) (hn : n ≠ 0) :
    (finalSampler c hc he ℓ lam).dim n = (fullSampler c hc he ℓ lam).dim n := by
  simp only [finalSampler, hl, ↓reduceIte]
  exact ZeroIndexSampler.atZero_dim_pos _ hn

theorem finalSampler_cl_pos (c : ℕ) (hc : 1 ≤ c) (he : Even c) (ℓ lam n : ℕ)
    (hl : lam ≠ 0) (hn : n ≠ 0) (w : Player) :
    HEq ((finalSampler c hc he ℓ lam).cl n w) ((fullSampler c hc he ℓ lam).cl n w) := by
  have hproj (A B : CL.Sampler 5) (h : A = B) : HEq (A.cl n w) (B.cl n w) := by
    subst B
    rfl
  have hS : finalSampler c hc he ℓ lam =
      ZeroIndexSampler.atZero (fullSampler c hc he ℓ lam) := if_neg hl
  exact (hproj _ _ hS).trans (ZeroIndexSampler.atZero_cl_pos _ hn w)

/-- One exponent controls all indices, including both exceptional zero cases. -/
theorem finalSampler_uniform_bound (c : ℕ) (hc : 1 ≤ c) (he : Even c) (ℓ : ℕ) :
    ∃ C, ∀ lam n,
      (finalSampler c hc he ℓ lam).TimeBoundAt n ((lam * n + 1) ^ C) C ∧
      (finalSampler c hc he ℓ lam).dim n ≤ (lam * n + 1) ^ C := by
  obtain ⟨C, hC⟩ := fullSampler_uniform_bound c hc he ℓ
  have hp : PolyBounded (fun v => v ^ C + 4 * v + 6) :=
    ((PolyBounded.id.pow C).add ((PolyBounded.const 4).mul PolyBounded.id)).add
      (PolyBounded.const 6)
  obtain ⟨D, hD⟩ := hp.exists_le_pow
  refine ⟨max D (max C 2), fun lam n => ?_⟩
  by_cases hl : lam = 0
  · subst lam
    simp only [finalSampler, ↓reduceIte, Nat.zero_mul, Nat.zero_add, one_pow]
    exact ⟨(ZeroIndexSampler.emptySampler_timeBound 5 n).mono (by rfl) (by omega), by simp [ZeroIndexSampler.emptySampler]⟩
  by_cases hn : n = 0
  · subst n
    simp only [finalSampler, hl, ↓reduceIte, Nat.mul_zero, Nat.zero_add, one_pow]
    exact ⟨(ZeroIndexSampler.atZero_timeBound_zero _).mono (by rfl) (by omega), by simp⟩
  have hlp : 1 ≤ lam := by omega
  have hnp : 1 ≤ n := by omega
  obtain ⟨ht, hd⟩ := hC lam n hlp hnp
  have hnv : n ≤ lam * n + 1 := by nlinarith
  have hv : 2 ≤ lam * n + 1 := by nlinarith
  have hs := (Nat.size_le.mpr Nat.lt_two_pow_self : n.size ≤ n)
  have he' := esize_nat_le n
  have hcoef : (lam * n + 1) ^ C + esize n + 5 ≤
      (lam * n + 1) ^ (max D (max C 2)) := by
    have hb := hD (lam * n + 1) hv
    have hpow := Nat.pow_le_pow_right (show 1 ≤ lam * n + 1 by omega)
      (le_max_left D (max C 2))
    omega
  have hdim := Nat.pow_le_pow_right (show 1 ≤ lam * n + 1 by omega)
    (show C ≤ max D (max C 2) by omega)
  constructor
  · simp only [finalSampler, hl, ↓reduceIte]
    exact (ZeroIndexSampler.atZero_timeBound_pos _ hn ht).mono hcoef (by omega)
  · rw [finalSampler_dim_pos c hc he ℓ lam n hl hn]
    exact hd.trans hdim

end MIPRE.Introspection.PauliSampler
end

end

/- MIPRE.Background.Introspection.CompleteMeasurements -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/





section

/-! # A common carrier for all honest introspection measurements

The concrete Pauli measurements and the full auxiliary family share the same
field register, original strategy register, and one extra qubit. The permutation
below moves that qubit past the original strategy register; it does not change
any measurement or require a completeness premise for the Pauli test.
-/

noncomputable section
namespace MIPRE.Introspection.Complete
open Matrix Finset Classical Weyl
open scoped Kronecker
set_option linter.unusedSectionVars false

variable {F A : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod 2) F] [Fintype A] [DecidableEq A] {m d ℓ t : ℕ} [NeZero m]

abbrev Seed (F : Type*) (m : ℕ) := QLD.Honest.Register F m
abbrev Answer (F A : Type*) (m d : ℕ) := ParsedAnswer (Seed F m) A (QLD.Answer F m d)

/-- The actual full Pauli answer carries the seed; other formats have a fixed
projection and zero effect at the distinguished Pauli questions. -/
def project : QLD.Answer F m d → Seed F m
  | .pauliAns x => x
  | _ => 0

variable (L : Bool → CL.CLFun F (Fin m → Bool) ℓ)
  (D : Seed F m → Seed F m → A → A → Bool)
  (R : SyncStrategy (Honest.sourceGame L D).doubled)

abbrev Space := (Seed F m × Fin R.d) × Fin 2

def shuffle : Space L D R ≃ (QLD.Honest.Space F m × Fin R.d) where
  toFun x := ((x.1.1, x.2), x.1.2)
  invFun x := ((x.1.1, x.2), x.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def pauliLift (M : Matrix (QLD.Honest.Space F m) (QLD.Honest.Space F m) ℂ) :
    Matrix (Space L D R) (Space L D R) ℂ :=
  registerOp (shuffle L D R) (aOp (HB := Fin R.d) M)

@[simp] theorem pauliLift_zero : pauliLift L D R 0 = 0 := by
  rw [pauliLift, aOp_zero]
  rfl

theorem pauliLift_mul (M N : Matrix (QLD.Honest.Space F m) (QLD.Honest.Space F m) ℂ) :
    pauliLift L D R (M * N) = pauliLift L D R M * pauliLift L D R N := by
  simp only [pauliLift, aOp_mul, registerOp_mul]

theorem pauliLift_isPVM {B : Type*} [Fintype B] [DecidableEq B]
    {M : B → Matrix (QLD.Honest.Space F m) (QLD.Honest.Space F m) ℂ} (hM : IsPVM M) :
    IsPVM (fun a => pauliLift L D R (M a)) :=
  registerOp_isPVM _ hM.aOp

theorem pauliLift_register (M : Matrix (Seed F m) (Seed F m) ℂ) :
    pauliLift L D R (M ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      aOp (HB := Fin 2) (M ⊗ₖ (1 : Matrix (Fin R.d) (Fin R.d) ℂ)) := by
  ext i j
  simp only [pauliLift, registerOp_apply, shuffle, Equiv.coe_fn_mk, aOp,
    kroneckerMap_apply]
  ring

def pauliOp (hm : m ∣ Fintype.card F) (q : QLD.Question F m) :
    Answer F A m d → Matrix (Space L D R) (Space L D R) ℂ :=
  Honest.parsedPauliOp (fun a => pauliLift L D R (QLD.Honest.answerOp hm q a))

theorem pauliOp_isPVM (hm : m ∣ Fintype.card F) (q : QLD.Question F m) :
    IsPVM (pauliOp (d := d) L D R hm q) :=
  Honest.parsedPauliOp_isPVM _ (pauliLift_isPVM L D R (QLD.Honest.answerOp_isPVM hm q))

def auxOp (hL : ∀ w, (L w).SupportedOn univ) (q : Honest.AuxQuestion ℓ)
    (a : Answer F A m d) : Matrix (Space L D R) (Space L D R) ℂ :=
  aOp (HB := Fin 2) (Honest.auxOp L D R hL q a)

theorem auxOp_isPVM (hL : ∀ w, (L w).SupportedOn univ) (q : Honest.AuxQuestion ℓ) :
    IsPVM (auxOp (d := d) L D R hL q) := (Honest.auxOp_isPVM L D R hL q).aOp

theorem pauliOp_pauliAns (hm : m ∣ Fintype.card F) (W : QLD.Bas) (x : Seed F m) :
    pauliOp L D R hm (.pauli W) (.pauli (.pauliAns x) : Answer F A m d) =
      aOp (HB := Fin 2) (QLD.Honest.pauliOp W x ⊗ₖ
        (1 : Matrix (Fin R.d) (Fin R.d) ℂ)) := by
  change pauliLift L D R (QLD.Honest.answerOp hm (.pauli W) (.pauliAns x)) = _
  rw [QLD.Honest.answerOp_pauli]
  exact pauliLift_register L D R _

theorem pauliOp_wrong (hm : m ∣ Fintype.card F) (W : QLD.Bas)
    (a : QLD.Answer F m d) (ha : (QLD.Question.pauli W).fmtOk a = false) :
    pauliOp L D R hm (.pauli W) (.pauli a : Answer F A m d) = 0 := by
  change pauliLift L D R (QLD.Honest.answerOp hm (.pauli W) a) = 0
  rw [QLD.Honest.answerOp_format_zero hm _ _ ha, pauliLift_zero]

theorem pauliOp_X (hm : m ∣ Fintype.card F) (x : Seed F m) :
    pauliOp L D R hm (.pauli .X) (.pauli (.pauliAns x) : Answer F A m d) =
      aOp (HB := Fin 2) (Honest.pauliXOp L D R x) :=
  pauliOp_pauliAns L D R hm .X x

theorem pauliOp_Z (hm : m ∣ Fintype.card F) (x : Seed F m) :
    pauliOp L D R hm (.pauli .Z) (.pauli (.pauliAns x) : Answer F A m d) =
      aOp (HB := Fin 2) (Honest.pauliZOp L D R x) := by
  rw [pauliOp_pauliAns]
  congr 1
  congr 1
  ext i j
  by_cases hij : i = j <;> simp [hij, QLD.Honest.pauliOp, QLD.Honest.basis, proj_wZ, zProj_apply,
    readout]

end MIPRE.Introspection.Complete
end

end

/- MIPRE.Background.Introspection.CompleteAnchors -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # The actual QLD Pauli answers pass the introspection anchor tests -/

noncomputable section
namespace MIPRE.Introspection.Complete
open Matrix Finset Classical
set_option linter.unusedSectionVars false

variable {F A : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod 2) F] [Fintype A] [DecidableEq A] {m d ℓ : ℕ} [NeZero m]
  (L : Bool → CL.CLFun F (Fin m → Bool) ℓ)
  (D : Seed F m → Seed F m → A → A → Bool)
  (R : SyncStrategy (Honest.sourceGame L D).doubled)

def seedAnswer : Answer F A m d → ParsedAnswer (Seed F m) A (Seed F m)
  | .pauli a => .pauli (project a)
  | .pair y a => .pair y a
  | .read y yp a => .read y yp a
  | .hide y yp x => .hide y yp x

theorem auxOp_seedAnswer (hL : ∀ w, (L w).SupportedOn univ)
    (q : Honest.AuxQuestion ℓ) (a : Answer F A m d) :
    Honest.auxOp L D R hL q a = Honest.auxOp L D R hL q (seedAnswer a) := by
  rcases q with ⟨q,w⟩
  cases q <;> cases a <;> rfl

theorem pauliOp_zero_or_seed (hm : m ∣ Fintype.card F) (W : QLD.Bas)
    (a : Answer F A m d) :
    pauliOp L D R hm (.pauli W) a = 0 ∨ ∃ x, a = .pauli (.pauliAns x) := by
  cases a with
  | pauli a =>
    cases a with
    | pauliAns x => exact Or.inr ⟨x,rfl⟩
    | val x | apoly x | dpoly x | bit x | bitPair x | bitTriple x =>
      exact Or.inl (pauliOp_wrong L D R hm W _ rfl)
  | pair y a | read y yp a | hide y yp x => exact Or.inl rfl

theorem anchor_check (p : QLD.Ty) (q : Honest.AuxQuestion ℓ)
    (DP : QLD.Ty → QLD.Ty → QLD.Answer F m d → QLD.Answer F m d → Bool)
    (x : Seed F m) (b : Answer F A m d) :
    TypedPredicate.check L (.pauli .X) (.pauli .Z) project D DP
      (.inl p) (.inr q) (.pauli (.pauliAns x)) b =
    TypedPredicate.check L (.pauli .X) (.pauli .Z) id D (fun _ _ _ _ => true)
      (.inl p) (.inr q) (.pauli x) (seedAnswer b) := by
  rcases q with ⟨q,w⟩
  cases q <;> cases b <;>
    simp [TypedPredicate.check, TypedPredicate.fits, TypedPredicate.directed,
      seedAnswer, project] <;> congr 1
  all_goals by_cases hp : p = .pauli .Z <;> simp [hp]

theorem anchor_check_swap (p : QLD.Ty) (q : Honest.AuxQuestion ℓ)
    (DP : QLD.Ty → QLD.Ty → QLD.Answer F m d → QLD.Answer F m d → Bool)
    (a b : Answer F A m d) :
    TypedPredicate.check L (.pauli .X) (.pauli .Z) project D DP (.inl p) (.inr q) a b =
    TypedPredicate.check L (.pauli .X) (.pauli .Z) project D DP (.inr q) (.inl p) b a := by
  simp [TypedPredicate.check, Bool.and_comm, Bool.and_left_comm]

theorem anchor_X_commute (hm : m ∣ Fintype.card F)
    (hL : ∀ w, (L w).SupportedOn univ) (w : Bool) (k : Fin ℓ) (hk : k.val = 0)
    (a b : Answer F A m d) :
    Commute (pauliOp L D R hm (.pauli .X) a) (auxOp L D R hL (.hide k,w) b) := by
  rcases pauliOp_zero_or_seed L D R hm .X a with ha | ⟨x,rfl⟩
  · rw [ha]; exact Commute.zero_left _
  rw [pauliOp_X, auxOp, auxOp_seedAnswer]
  have hc := Honest.parsedPauliX_hide_commute L D R w (hL w)
    (.pauli x) (seedAnswer b)
  change Commute (aOp (HB := Fin 2) (Honest.pauliXOp L D R x))
    (aOp (HB := Fin 2) (Honest.parsedHideOp L D R w k.val (hL w) (seedAnswer b)))
  rw [hk]
  change _ * _ = _ * _
  rw [← aOp_mul, ← aOp_mul]
  exact congrArg (aOp (HB := Fin 2)) hc.eq

theorem anchor_Z_commute (hm : m ∣ Fintype.card F)
    (hL : ∀ w, (L w).SupportedOn univ) (w : Bool) (a b : Answer F A m d) :
    Commute (pauliOp L D R hm (.pauli .Z) a) (auxOp L D R hL (.sample,w) b) := by
  rcases pauliOp_zero_or_seed L D R hm .Z a with ha | ⟨x,rfl⟩
  · rw [ha]; exact Commute.zero_left _
  rw [pauliOp_Z, auxOp, auxOp_seedAnswer]
  have hc := Honest.parsedPauliZ_sample_commute L D R w (.pauli x) (seedAnswer b)
  change _ * _ = _ * _
  rw [← aOp_mul, ← aOp_mul]
  exact congrArg (aOp (HB := Fin 2)) hc.eq

theorem anchor_X_reject (hm : m ∣ Fintype.card F)
    (hL : ∀ w, (L w).SupportedOn univ) (w : Bool) (k : Fin ℓ) (hk : k.val = 0)
    (DP : QLD.Ty → QLD.Ty → QLD.Answer F m d → QLD.Answer F m d → Bool)
    (a b : Answer F A m d)
    (hr : TypedPredicate.check L (.pauli .X) (.pauli .Z) project D DP
      (.inl (.pauli .X)) (.inr (.hide k,w)) a b = false) :
    pauliOp L D R hm (.pauli .X) a * auxOp L D R hL (.hide k,w) b = 0 := by
  rcases pauliOp_zero_or_seed L D R hm .X a with ha | ⟨x,rfl⟩
  · rw [ha, zero_mul]
  rw [anchor_check] at hr
  have hz := Honest.parsedPauliX_hide_reject_zero L D R (.pauli .X : QLD.Ty)
    (.pauli .Z) (fun _ _ _ _ => true) w k hk (hL w) (.pauli x) (seedAnswer b) hr
  rw [pauliOp_X, auxOp, auxOp_seedAnswer, ← aOp_mul]
  change aOp (HB := Fin 2) (Honest.pauliXOp L D R x *
    Honest.parsedHideOp L D R w k.val (hL w) (seedAnswer b)) = 0
  rw [hk]
  exact (congrArg (aOp (HB := Fin 2)) hz).trans aOp_zero

theorem anchor_Z_reject (hm : m ∣ Fintype.card F)
    (hL : ∀ w, (L w).SupportedOn univ) (w : Bool)
    (DP : QLD.Ty → QLD.Ty → QLD.Answer F m d → QLD.Answer F m d → Bool)
    (a b : Answer F A m d)
    (hr : TypedPredicate.check L (.pauli .X) (.pauli .Z) project D DP
      (.inl (.pauli .Z)) (.inr (.sample,w)) a b = false) :
    pauliOp L D R hm (.pauli .Z) a * auxOp L D R hL (.sample,w) b = 0 := by
  rcases pauliOp_zero_or_seed L D R hm .Z a with ha | ⟨x,rfl⟩
  · rw [ha, zero_mul]
  rw [anchor_check] at hr
  have hz := Honest.parsedPauliZ_sample_reject_zero L D R (.pauli .X : QLD.Ty)
    (.pauli .Z) (fun _ _ _ _ => true) w (.pauli x) (seedAnswer b) hr
  rw [pauliOp_Z, auxOp, auxOp_seedAnswer, ← aOp_mul]
  exact (congrArg (aOp (HB := Fin 2)) hz).trans aOp_zero

end MIPRE.Introspection.Complete
end

end

/- MIPRE.Background.Introspection.DecisionCompilerCutoff -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # A binary answer cutoff for the compiled introspection decider

The cutoff covers full register triples and original answers. Its computation
uses binary comparison and three binary shifts; its numeric value is never
expanded into a unary counter.
-/

noncomputable section
namespace MIPRE.Introspection.DecisionCompiler
open Cost Cost.PolyTimeFun Polynomial

def answerBound (Q R : ℕ) : ℕ := 8 * max 1 (max Q R)

def maxNat : PolyTimeFun (ℕ × ℕ) ℕ := ite leNat snd fst
@[simp] theorem maxNat_apply (x : ℕ × ℕ) : maxNat x = max x.1 x.2 := by
  simp only [maxNat, PolyTimeFun.ite_apply, leNat_apply, snd_apply, fst_apply,
    decide_eq_true_eq]
  split_ifs with h
  · exact (Nat.max_eq_right h).symm
  · exact (Nat.max_eq_left (by omega)).symm

def doubleNat : PolyTimeFun ℕ ℕ := natBit.comp ((const false).pair (PolyTimeFun.id ℕ))
@[simp] theorem doubleNat_apply (n : ℕ) : doubleNat n = 2*n := by
  simp [doubleNat, Nat.bit_val]

def cutoff : PolyTimeFun (ℕ × ℕ) ℕ :=
  (doubleNat.comp (doubleNat.comp doubleNat)).comp
    (maxNat.comp ((const 1).pair maxNat))

@[simp] theorem cutoff_apply (Q R : ℕ) : cutoff (Q,R) = answerBound Q R := by
  simp [cutoff, answerBound]
  omega

/-- The concrete binary cutoff fits one fixed introspection answer budget. -/
theorem answerBound_ansBound {c : ℕ} (hc : 1 ≤ c) :
    ∃ K, ∀ lam n, 1 ≤ lam → 1 ≤ n →
      answerBound (SourceCompiler.registerBits c lam n) (SourceCompiler.originalBound lam n) ≤
        ansBound K lam n := by
  let d := 2*(3*c+1)
  obtain ⟨K,hK⟩ := polynomial_ansBound (8*X^d) 1
  refine ⟨K, fun lam n hl hn => ?_⟩
  let u := lam*n
  let H := PauliSamplerParameters.widthBound c u
  let B := ansBound 1 lam n
  obtain ⟨hk, _, hm⟩ := PauliSamplerParameters.parameters_le_widthBound hc (le_refl u)
  have hH : H ≤ (3*c+1)*(u+1) := by
    dsimp [H, PauliSamplerParameters.widthBound]
    nlinarith
  have hQ : SourceCompiler.registerBits c lam n ≤ B^d := by
    calc SourceCompiler.registerBits c lam n
        ≤ 2^H * 2^H := Nat.mul_le_mul
          (Nat.pow_le_pow_right (by decide) hm)
          (hk.trans (Nat.lt_two_pow_self.le))
      _ = 2^(2*H) := by rw [← pow_add]; congr 1; omega
      _ ≤ 2^((u+1)*d) := Nat.pow_le_pow_right (by decide) (by dsimp [d]; nlinarith)
      _ = B^d := by simp [B, ansBound, u, pow_mul]
  have hB : 1 ≤ B := Nat.one_le_pow _ _ (by decide)
  have hd : 1 ≤ d := by dsimp [d]; omega
  have hR : SourceCompiler.originalBound lam n ≤ B^d := by
    calc SourceCompiler.originalBound lam n ≤ B := by
          apply Nat.pow_le_pow_right (by decide)
          change u ≤ (u+1)^1
          simp
      _ ≤ B^d := by simpa only [pow_one] using Nat.pow_le_pow_right hB hd
  have hmB : max 1 (max (SourceCompiler.registerBits c lam n)
      (SourceCompiler.originalBound lam n)) ≤ B^d :=
    max_le (Nat.one_le_pow _ _ hB) (max_le hQ hR)
  calc answerBound (SourceCompiler.registerBits c lam n) (SourceCompiler.originalBound lam n)
      ≤ 8*B^d := Nat.mul_le_mul_left _ hmB
    _ ≤ ansBound K lam n := by
      simpa only [eval_mul, eval_ofNat, eval_pow, eval_X] using hK lam n hl hn

end MIPRE.Introspection.DecisionCompiler

end
end

/- MIPRE.Background.Introspection.CompleteSampled -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Every edge of the full introspection graph has perfect honest play -/

noncomputable section
namespace MIPRE.Introspection.Complete
open Matrix Finset Classical
set_option linter.unusedSectionVars false

variable {F A : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod 2) F] [Fintype A] [DecidableEq A] {m d ℓ : ℕ} [NeZero m]
  (L : Bool → CL.CLFun F (Fin m → Bool) ℓ)
  (D : Seed F m → Seed F m → A → A → Bool)
  (R : SyncStrategy (Honest.sourceGame L D).doubled)

def sampleOp (hm : m ∣ Fintype.card F) (hL : ∀ w, (L w).SupportedOn univ)
    (c : QLD.Content F m) : QuestionType QLD.Ty ℓ → Answer F A m d →
      Matrix (Space L D R) (Space L D R) ℂ
  | .inl p => pauliOp L D R hm (c.question hm p)
  | .inr q => auxOp L D R hL q

def sampleCheck (hm : m ∣ Fintype.card F) (c : QLD.Content F m) :=
  TypedPredicate.check L (.pauli .X : QLD.Ty) (.pauli .Z) project D
    (fun p q => QLD.accepts hm (c.question hm p) (c.question hm q) (d := d))

theorem pauli_adj (p q : QLD.Ty)
    (h : TypeGraph.Adj (ℓ := ℓ) QLD.adj (.pauli .X) (.pauli .Z) (.inl p) (.inl q)) :
    QLD.adj p q = true := by
  change TypeGraph.adj QLD.adj (.pauli .X) (.pauli .Z) (.inl p) (.inl q) = true at h
  rwa [TypeGraph.adj_pauli QLD.adj _ _ QLD.adj_symm QLD.adj_self] at h

theorem pauli_pair_commute (hm : m ∣ Fintype.card F) (c : QLD.Content F m)
    (p q : QLD.Ty) (h : QLD.adj p q = true) (a b : Answer F A m d) :
    Commute (pauliOp L D R hm (c.question hm p) a)
      (pauliOp L D R hm (c.question hm q) b) := by
  cases a <;> cases b <;>
    simp only [pauliOp, Honest.parsedPauliOp, Commute.zero_left, Commute.zero_right]
  change _ * _ = _ * _
  rw [← pauliLift_mul, ← pauliLift_mul]
  exact congrArg (pauliLift L D R) (QLD.Honest.answerOp_sampled_commute hm c p q h _ _).eq

theorem pauli_pair_reject (hm : m ∣ Fintype.card F) (hd : 1 ≤ d) (c : QLD.Content F m)
    (p q : QLD.Ty) (h : QLD.adj p q = true) (a b : Answer F A m d)
    (hr : sampleCheck L D hm c (.inl p) (.inl q) a b = false) :
    pauliOp L D R hm (c.question hm p) a * pauliOp L D R hm (c.question hm q) b = 0 := by
  cases a <;> cases b <;> simp only [pauliOp, Honest.parsedPauliOp, zero_mul, mul_zero]
  rename_i a b
  rw [← pauliLift_mul]
  apply (congrArg (pauliLift L D R) ?_).trans (pauliLift_zero L D R)
  by_cases ht : p = q
  · subst q
    by_cases hab : a = b
    · subst b
      apply QLD.Honest.answerOp_sampled_reject hm hd c p p h a a
      simpa [sampleCheck, TypedPredicate.check, TypedPredicate.fits, TypedPredicate.directed] using hr
    · exact (QLD.Honest.answerOp_isPVM hm _).orthogonal hab
  · apply QLD.Honest.answerOp_sampled_reject hm hd c p q h a b
    simpa [sampleCheck, TypedPredicate.check, TypedPredicate.fits, TypedPredicate.directed, ht] using hr

theorem sampleOp_commute (hm : m ∣ Fintype.card F) (hL : ∀ w, (L w).SupportedOn univ)
    (hR : R.IsPCC) (c : QLD.Content F m) (p q : QuestionType QLD.Ty ℓ)
    (h : TypeGraph.Adj QLD.adj (.pauli .X) (.pauli .Z) p q) (a b : Answer F A m d) :
    Commute (sampleOp L D R hm hL c p a) (sampleOp L D R hm hL c q b) := by
  cases p with
  | inl p =>
    cases q with
    | inl q => exact pauli_pair_commute L D R hm c p q (pauli_adj p q h) a b
    | inr q =>
      obtain ⟨q,w⟩ := q
      rcases (TypeGraph.adj_pauli_aux_iff QLD.adj (.pauli .X) (.pauli .Z) p q w).mp h with
        ⟨rfl,k,rfl,hk⟩ | ⟨rfl,rfl⟩
      · exact anchor_X_commute L D R hm hL w k hk a b
      · exact anchor_Z_commute L D R hm hL w a b
  | inr p =>
    cases q with
    | inl q =>
      have hs := TypeGraph.symmetric QLD.adj (.pauli .X) (.pauli .Z) _ _ h
      obtain ⟨p,w⟩ := p
      rcases (TypeGraph.adj_pauli_aux_iff QLD.adj (.pauli .X) (.pauli .Z) q p w).mp hs with
        ⟨rfl,k,rfl,hk⟩ | ⟨rfl,rfl⟩
      · exact (anchor_X_commute L D R hm hL w k hk b a).symm
      · exact (anchor_Z_commute L D R hm hL w b a).symm
    | inr q =>
      change _ * _ = _ * _
      simp only [sampleOp, auxOp, ← aOp_mul]
      exact congrArg (aOp (HB := Fin 2))
        (Honest.auxOp_commute L D R hL hR QLD.adj (.pauli .X) (.pauli .Z) p q h a b).eq

theorem sampleOp_reject (hm : m ∣ Fintype.card F) (hd : 1 ≤ d)
    (hL : ∀ w, (L w).SupportedOn univ) (hR : R.IsPCC) (hval : R.value = 1)
    (c : QLD.Content F m) (p q : QuestionType QLD.Ty ℓ)
    (h : TypeGraph.Adj QLD.adj (.pauli .X) (.pauli .Z) p q) (a b : Answer F A m d)
    (hr : sampleCheck L D hm c p q a b = false) :
    sampleOp L D R hm hL c p a * sampleOp L D R hm hL c q b = 0 := by
  cases p with
  | inl p =>
    cases q with
    | inl q => exact pauli_pair_reject L D R hm hd c p q (pauli_adj p q h) a b hr
    | inr q =>
      obtain ⟨q,w⟩ := q
      rcases (TypeGraph.adj_pauli_aux_iff QLD.adj (.pauli .X) (.pauli .Z) p q w).mp h with
        ⟨rfl,k,rfl,hk⟩ | ⟨rfl,rfl⟩
      · exact anchor_X_reject L D R hm hL w k hk _ a b hr
      · exact anchor_Z_reject L D R hm hL w _ a b hr
  | inr p =>
    cases q with
    | inl q =>
      rw [(sampleOp_commute L D R hm hL hR c _ _ h a b).eq]
      have hr' : sampleCheck L D hm c (.inl q) (.inr p) b a = false := by
        change TypedPredicate.check _ _ _ _ _ _ _ _ _ _ = false
        rwa [anchor_check_swap]
      have hs := TypeGraph.symmetric QLD.adj (.pauli .X) (.pauli .Z) _ _ h
      obtain ⟨p,w⟩ := p
      rcases (TypeGraph.adj_pauli_aux_iff QLD.adj (.pauli .X) (.pauli .Z) q p w).mp hs with
        ⟨rfl,k,rfl,hk⟩ | ⟨rfl,rfl⟩
      · exact anchor_X_reject L D R hm hL w k hk _ b a hr'
      · exact anchor_Z_reject L D R hm hL w _ b a hr'
    | inr q =>
      simp only [sampleOp, auxOp, ← aOp_mul]
      exact (congrArg (aOp (HB := Fin 2))
        (Honest.auxOp_reject_zero L D R hL hR hval QLD.adj (.pauli .X) (.pauli .Z)
          project _ p q h a b hr)).trans aOp_zero

end MIPRE.Introspection.Complete
end

end

/- MIPRE.Background.Introspection.CompleteGame -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Perfect PCC completeness of the concrete full typed introspection game

The sampler is the twenty-six-type Pauli CL presentation, with all auxiliary
vertices, and the predicate is the actual parsed introspection predicate with
the QLD decider. A perfect original PCC strategy gives a perfect PCC strategy
on the common seed register tensor the original auxiliary space tensor one
qubit. Original CL seeds are indexed by the Pauli field register; no executable
compiler or arbitrary seed-padding claim is made here.
-/

noncomputable section
namespace MIPRE.Introspection.Complete
open Matrix Finset Classical
set_option linter.unusedSectionVars false

variable {F A : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod 2) F] [Fintype A] [DecidableEq A] {m d ℓ t : ℕ} [NeZero m]
  (L : Bool → CL.CLFun F (Fin m → Bool) ℓ)
  (D : Seed F m → Seed F m → A → A → Bool)

abbrev Question (m t ℓ : ℕ) :=
  CL.Detyping.Question (QuestionType QLD.Ty ℓ) (Fin ((3*m+3)*t))

def pauliCheck (hm : m ∣ Fintype.card F) (b : Module.Basis (Fin t) (ZMod 2) F)
    (p q : QLD.Ty) (x y : Fin ((3*m+3)*t) → ZMod 2) :
    QLD.Answer F m d → QLD.Answer F m d → Bool :=
  QLD.accepts hm (QLD.PauliCL.binaryQuestion b p x) (QLD.PauliCL.binaryQuestion b q y)

def game (hm : m ∣ Fintype.card F) (b : Module.Basis (Fin t) (ZMod 2) F) :=
  TypedEstimates.parsedGame QLD.adj (.pauli .X) (.pauli .Z)
    (QLD.PauliCL.binaryPresentation hm b) L (project (d := d)) D (pauliCheck hm b)

def query (hm : m ∣ Fintype.card F) (b : Module.Basis (Fin t) (ZMod 2) F)
    (p : QuestionType QLD.Ty ℓ) (c : QLD.Content F m) : Question m t ℓ :=
  (p, (TypedPresentation.family (QLD.PauliCL.binaryPresentation hm b) p).eval
    (QLD.PauliCL.binaryVectorEquiv b (QLD.PauliCL.contentVector c)))

variable (R : SyncStrategy (Honest.sourceGame L D).doubled)

def op (hm : m ∣ Fintype.card F) (b : Module.Basis (Fin t) (ZMod 2) F)
    (hL : ∀ w, (L w).SupportedOn univ) (q : Question m t ℓ) :
    Answer F A m d → Matrix (Space L D R) (Space L D R) ℂ :=
  match q.1 with
  | .inl p => pauliOp L D R hm (QLD.PauliCL.binaryQuestion b p q.2)
  | .inr p => auxOp L D R hL p

theorem op_isPVM (hm : m ∣ Fintype.card F) (b : Module.Basis (Fin t) (ZMod 2) F)
    (hL : ∀ w, (L w).SupportedOn univ) (q : Question m t ℓ) :
    IsPVM (op (d := d) L D R hm b hL q) := by
  rcases q with ⟨q,x⟩
  cases q with
  | inl p => exact pauliOp_isPVM L D R hm _
  | inr p => exact auxOp_isPVM L D R hL p

theorem op_query (hm : m ∣ Fintype.card F) (b : Module.Basis (Fin t) (ZMod 2) F)
    (hL : ∀ w, (L w).SupportedOn univ) (p : QuestionType QLD.Ty ℓ)
    (c : QLD.Content F m) (a : Answer F A m d) :
    op L D R hm b hL (query hm b p c) a = sampleOp L D R hm hL c p a := by
  cases p with
  | inl p =>
    change pauliOp L D R hm (QLD.PauliCL.binaryQuestion b p
      ((QLD.PauliCL.binaryPresentation hm b p).eval _)) a = _
    rw [QLD.PauliCL.binaryQuestion_presentation]
    rfl
  | inr p => rfl

set_option backward.isDefEq.respectTransparency false in
theorem check_query (hm : m ∣ Fintype.card F) (b : Module.Basis (Fin t) (ZMod 2) F)
    (p q : QuestionType QLD.Ty ℓ) (c : QLD.Content F m) (a a' : Answer F A m d) :
    (game L D hm b).D (query hm b p c) (query hm b q c) a a' =
      sampleCheck L D hm c p q a a' := by
  change TypedEstimates.questionCheck L (.pauli .X) (.pauli .Z) project D (pauliCheck hm b)
    (query hm b p c) (query hm b q c) a a' = _
  cases p <;> cases q <;> cases a <;> cases a' <;>
    simp only [TypedEstimates.questionCheck, sampleCheck, TypedPredicate.check,
      query, TypedPresentation.family, pauliCheck, QLD.PauliCL.binaryQuestion_presentation]

/-- A positive-probability question pair retains an actual common content
witness and an edge of the full introspection graph. -/
theorem game_positive_content (hm : m ∣ Fintype.card F)
    (b : Module.Basis (Fin t) (ZMod 2) F) (q r : Question m t ℓ)
    (h : 0 < (game (d := d) L D hm b).μ q r) :
    ∃ (c : QLD.Content F m) (p s : QuestionType QLD.Ty ℓ),
      TypeGraph.Adj QLD.adj (.pauli .X) (.pauli .Z) p s ∧
      q = query hm b p c ∧ r = query hm b s c := by
  let E := TypeGraph.Adj (ℓ := ℓ) QLD.adj (.pauli .X) (.pauli .Z)
  let P := fun _ : Bool => TypedPresentation.family (ℓ := ℓ) (QLD.PauliCL.binaryPresentation hm b)
  have hex : ∃ z : CL.Detyping.TypedSeed E (Fin ((3*m+3)*t)),
      (CL.Detyping.typedQuestion P false z, CL.Detyping.typedQuestion P true z) = (q,r) := by
    by_contra hn
    push Not at hn
    have hz : (game (d := d) L D hm b).μ q r = 0 := by
      change SampledGame.dist (CL.Detyping.typedQuestion P false)
        (CL.Detyping.typedQuestion P true) q r = 0
      simp only [SampledGame.dist, if_neg (hn _), sum_const_zero, mul_zero]
    rw [hz] at h
    exact (lt_irrefl 0 h).elim
  obtain ⟨⟨e,x⟩,he⟩ := hex
  obtain ⟨c,hc⟩ := (QLD.PauliCL.contentEquiv.trans
    (QLD.PauliCL.binaryVectorEquiv (m := m) b).toEquiv).surjective x
  change QLD.PauliCL.binaryVectorEquiv b (QLD.PauliCL.contentVector c) = x at hc
  subst x
  refine ⟨c,e.val.1,e.val.2,?_,?_,?_⟩
  · simpa only [CL.Graph.edges, mem_filter, mem_univ, true_and] using e.property
  · exact (congrArg Prod.fst he).symm
  · exact (congrArg Prod.snd he).symm

theorem op_commute (hm : m ∣ Fintype.card F) (b : Module.Basis (Fin t) (ZMod 2) F)
    (hL : ∀ w, (L w).SupportedOn univ) (hR : R.IsPCC)
    (q r : Question m t ℓ) (h : 0 < (game (d := d) L D hm b).μ q r)
    (a a' : Answer F A m d) :
    Commute (op L D R hm b hL q a) (op L D R hm b hL r a') := by
  obtain ⟨c,p,s,he,rfl,rfl⟩ := game_positive_content L D hm b q r h
  rw [op_query, op_query]
  exact sampleOp_commute L D R hm hL hR c p s he a a'

theorem op_reject (hm : m ∣ Fintype.card F) (b : Module.Basis (Fin t) (ZMod 2) F)
    (hd : 1 ≤ d) (hL : ∀ w, (L w).SupportedOn univ) (hR : R.IsPCC) (hv : R.value = 1)
    (q r : Question m t ℓ) (h : 0 < (game (d := d) L D hm b).μ q r)
    (a a' : Answer F A m d) (hr : (game L D hm b).D q r a a' = false) :
    op L D R hm b hL q a * op L D R hm b hL r a' = 0 := by
  obtain ⟨c,p,s,he,rfl,rfl⟩ := game_positive_content L D hm b q r h
  rw [op_query, op_query]
  rw [check_query] at hr
  exact sampleOp_reject L D R hm hd hL hR hv c p s he a a' hr

/-- The actual common-carrier strategy for the complete typed game. -/
def strategy (hm : m ∣ Fintype.card F) (b : Module.Basis (Fin t) (ZMod 2) F)
    (hL : ∀ w, (L w).SupportedOn univ) : SyncStrategy (game (d := d) L D hm b).doubled where
  d := Fintype.card (Space L D R)
  d_pos := by
    let : Nonempty (Fin R.d) := Fin.pos_iff_nonempty.mp R.d_pos
    exact Fintype.card_pos
  P :=
    { M := fun q a => registerOp (Fintype.equivFin (Space L D R)).symm (op L D R hm b hL q.2 a)
      selfAdjoint := fun q a => by
        rw [Matrix.star_eq_conjTranspose]
        exact (registerOp_isPVM _ (op_isPVM L D R hm b hL q.2)).isSelfAdjoint a
      projective := fun q a => (registerOp_isPVM _ (op_isPVM L D R hm b hL q.2)).idem a
      normalized := fun q => (registerOp_isPVM _ (op_isPVM L D R hm b hL q.2)).sum_eq_one }

theorem doubled_positive (hm : m ∣ Fintype.card F)
    (b : Module.Basis (Fin t) (ZMod 2) F) (p q : Bool × Question m t ℓ)
    (h : 0 < (game (d := d) L D hm b).doubled.μ p q) :
    (p.1 = false ∧ q.1 = true) ∧ 0 < (game (d := d) L D hm b).μ p.2 q.2 := by
  have ht : p.1 = false ∧ q.1 = true := by
    by_contra hn
    simp only [Game.doubled_μ, if_neg hn] at h
    exact (lt_irrefl 0 h).elim
  exact ⟨ht,by simpa only [Game.doubled_μ, if_pos ht] using h⟩

set_option backward.isDefEq.respectTransparency false in
theorem strategy_isPCC (hm : m ∣ Fintype.card F) (b : Module.Basis (Fin t) (ZMod 2) F)
    (hL : ∀ w, (L w).SupportedOn univ) (hR : R.IsPCC) :
    (strategy (d := d) L D R hm b hL).IsPCC := by
  intro p q h a a'
  have hh := congrArg (registerOp (Fintype.equivFin (Space L D R)).symm)
    (op_commute L D R hm b hL hR p.2 q.2 (doubled_positive L D hm b p q h).2 a a').eq
  simpa only [strategy, registerOp_mul] using hh

set_option backward.isDefEq.respectTransparency false in
theorem strategy_value (hm : m ∣ Fintype.card F) (b : Module.Basis (Fin t) (ZMod 2) F)
    (hd : 1 ≤ d) (hL : ∀ w, (L w).SupportedOn univ) (hR : R.IsPCC) (hv : R.value = 1) :
    (strategy (d := d) L D R hm b hL).value = 1 := by
  rw [SyncStrategy.value_eq_tracialValue]
  apply tracialValue_eq_one_of_re_eq_zero
  intro p q h a a' hr
  obtain ⟨ht,hμ⟩ := doubled_positive L D hm b p q h
  have hd' : (game L D hm b).D p.2 q.2 a a' = false := by
    change (if p.1 = false ∧ q.1 = true then (game L D hm b).D p.2 q.2 a a' else false) = false at hr
    simpa only [if_pos ht] using hr
  have hh := congrArg (registerOp (Fintype.equivFin (Space L D R)).symm)
    (op_reject L D R hm b hd hL hR hv p.2 q.2 hμ a a' hd')
  rw [show registerOp (Fintype.equivFin (Space L D R)).symm
    (0 : Matrix (Space L D R) (Space L D R) ℂ) = 0 from rfl] at hh
  have hz : (strategy (d := d) L D R hm b hL).P.M p a * (strategy L D R hm b hL).P.M q a' = 0 := by
    simpa only [strategy, registerOp_mul] using hh
  rw [hz, normalizedTrace_apply, Matrix.trace_zero, mul_zero, Complex.zero_re]

/-- Full typed-game completeness with explicit register and source dimension. -/
theorem exists_perfectPCC (hm : m ∣ Fintype.card F) (b : Module.Basis (Fin t) (ZMod 2) F)
    (hd : 1 ≤ d) (hL : ∀ w, (L w).SupportedOn univ) (hR : R.IsPCC) (hv : R.value = 1) :
    ∃ Q : SyncStrategy (game (d := d) L D hm b).doubled,
      Q.IsPCC ∧ Q.value = 1 ∧ Q.d = 2 * Fintype.card (Seed F m) * R.d := by
  refine ⟨strategy L D R hm b hL, strategy_isPCC L D R hm b hL hR,
    strategy_value L D R hm b hd hL hR hv, ?_⟩
  simp [strategy, Space, Fintype.card_prod]
  ring

end MIPRE.Introspection.Complete
end

end

/- MIPRE.Background.Introspection.BinaryMeasurements -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # The honest Pauli measurements on the binary source register

A self-dual field basis transports the actual quantum projectors to qubit
coordinates. The original CL functions remain binary; they are not assumed
to arise by downsizing field-linear CL functions.
-/

noncomputable section
namespace MIPRE.Introspection.BinaryComplete
open Matrix Finset Classical Weyl
open scoped Kronecker
set_option linter.unusedSectionVars false

abbrev Coord (m t : ℕ) := (Fin m → Bool) × Fin t
abbrev Seed (m t : ℕ) := Coord m t → ZMod 2
abbrev Answer (F A : Type*) (m t d : ℕ) := ParsedAnswer (Seed m t) A (QLD.Answer F m d)

variable {F A : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod 2) F] [Fintype A] [DecidableEq A] {m d ℓ t : ℕ} [NeZero m]
  (b : Module.Basis (Fin t) (ZMod 2) F)
  (L : Bool → CL.CLFun (ZMod 2) (Coord m t) ℓ)
  (D : Seed m t → Seed m t → A → A → Bool)
  (R : SyncStrategy (Honest.sourceGame L D).doubled)

def project : QLD.Answer F m d → Seed m t
  | .pauliAns x => binEquiv b x
  | _ => 0

abbrev Space := (Seed m t × Fin R.d) × Fin 2

def shuffle : Space L D R ≃ (QLD.Honest.Space F m × Fin R.d) where
  toFun x := (((binEquiv b).symm x.1.1, x.2), x.1.2)
  invFun x := ((binEquiv b x.1.1, x.2), x.1.2)
  left_inv x := by simp
  right_inv x := by simp

def pauliLift (M : Matrix (QLD.Honest.Space F m) (QLD.Honest.Space F m) ℂ) :
    Matrix (Space L D R) (Space L D R) ℂ :=
  registerOp (shuffle b L D R) (aOp (HB := Fin R.d) M)

@[simp] theorem pauliLift_zero : pauliLift b L D R 0 = 0 := by
  rw [pauliLift, aOp_zero]
  rfl

theorem pauliLift_mul (M N : Matrix (QLD.Honest.Space F m) (QLD.Honest.Space F m) ℂ) :
    pauliLift b L D R (M * N) = pauliLift b L D R M * pauliLift b L D R N := by
  simp only [pauliLift, aOp_mul, registerOp_mul]

theorem pauliLift_isPVM {B : Type*} [Fintype B] [DecidableEq B]
    {M : B → Matrix (QLD.Honest.Space F m) (QLD.Honest.Space F m) ℂ} (hM : IsPVM M) :
    IsPVM (fun a => pauliLift b L D R (M a)) := registerOp_isPVM _ hM.aOp

theorem pauliLift_register (M : Matrix (QLD.Honest.Register F m) (QLD.Honest.Register F m) ℂ) :
    pauliLift b L D R (M ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      aOp (HB := Fin 2) (registerOp (binEquiv b).symm M ⊗ₖ
        (1 : Matrix (Fin R.d) (Fin R.d) ℂ)) := by
  ext i j
  simp only [pauliLift, registerOp_apply, shuffle, Equiv.coe_fn_mk, aOp, kroneckerMap_apply]
  ring

def pauliOp (hm : m ∣ Fintype.card F) (q : QLD.Question F m) :
    Answer F A m t d → Matrix (Space L D R) (Space L D R) ℂ :=
  Honest.parsedPauliOp (fun a => pauliLift b L D R (QLD.Honest.answerOp hm q a))

theorem pauliOp_isPVM (hm : m ∣ Fintype.card F) (q : QLD.Question F m) :
    IsPVM (pauliOp (d := d) b L D R hm q) :=
  Honest.parsedPauliOp_isPVM _ (pauliLift_isPVM b L D R (QLD.Honest.answerOp_isPVM hm q))

def auxOp (hL : ∀ w, (L w).SupportedOn univ) (q : Honest.AuxQuestion ℓ)
    (a : Answer F A m t d) : Matrix (Space L D R) (Space L D R) ℂ :=
  aOp (HB := Fin 2) (Honest.auxOp L D R hL q a)

theorem auxOp_isPVM (hL : ∀ w, (L w).SupportedOn univ) (q : Honest.AuxQuestion ℓ) :
    IsPVM (auxOp (F := F) (d := d) L D R hL q) := (Honest.auxOp_isPVM L D R hL q).aOp

theorem pauliOp_wrong (hm : m ∣ Fintype.card F) (W : QLD.Bas)
    (a : QLD.Answer F m d) (ha : (QLD.Question.pauli W).fmtOk a = false) :
    pauliOp b L D R hm (.pauli W) (.pauli a : Answer F A m t d) = 0 := by
  change pauliLift b L D R (QLD.Honest.answerOp hm (.pauli W) a) = 0
  rw [QLD.Honest.answerOp_format_zero hm _ _ ha, pauliLift_zero]

theorem pauliOp_X (hb : LowDegree.IsSelfDualBasis b) (hm : m ∣ Fintype.card F)
    (x : QLD.Honest.Register F m) :
    pauliOp b L D R hm (.pauli .X) (.pauli (.pauliAns x) : Answer F A m t d) =
      aOp (HB := Fin 2) (Honest.pauliXOp L D R (binEquiv b x)) := by
  change pauliLift b L D R (QLD.Honest.answerOp hm (.pauli .X) (.pauliAns x)) = _
  rw [QLD.Honest.answerOp_pauli]
  change pauliLift b L D R (proj wX x ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) = _
  rw [pauliLift_register]
  have hx : registerOp (binEquiv b).symm (proj wX x) = proj wX (binEquiv b x) := by
    have he := congrArg (registerOp (binEquiv (n := Fin m → Bool) b).symm) (proj_wX_binEquiv hb x)
    change registerOp (binEquiv b).symm (registerOp (binEquiv b) _) = _ at he
    rw [registerOp_inv] at he
    exact he.symm
  rw [hx]
  rfl

theorem pauliOp_Z (hb : LowDegree.IsSelfDualBasis b) (hm : m ∣ Fintype.card F)
    (x : QLD.Honest.Register F m) :
    pauliOp b L D R hm (.pauli .Z) (.pauli (.pauliAns x) : Answer F A m t d) =
      aOp (HB := Fin 2) (Honest.pauliZOp L D R (binEquiv b x)) := by
  change pauliLift b L D R (QLD.Honest.answerOp hm (.pauli .Z) (.pauliAns x)) = _
  rw [QLD.Honest.answerOp_pauli]
  change pauliLift b L D R (proj wZ x ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) = _
  rw [pauliLift_register]
  have hz : registerOp (binEquiv b).symm (proj wZ x) = proj wZ (binEquiv b x) := by
    have he := congrArg (registerOp (binEquiv (n := Fin m → Bool) b).symm) (proj_wZ_binEquiv hb x)
    change registerOp (binEquiv b).symm (registerOp (binEquiv b) _) = _ at he
    rw [registerOp_inv] at he
    exact he.symm
  rw [hz]
  congr 1
  congr 1
  ext i j
  by_cases hij : i = j <;> simp [hij, proj_wZ, zProj_apply, readout]

end MIPRE.Introspection.BinaryComplete
end

end

/- MIPRE.Background.Introspection.BinaryAnchors -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # The actual QLD Pauli answers pass the introspection anchor tests -/

noncomputable section
namespace MIPRE.Introspection.BinaryComplete
open Matrix Finset Classical
set_option linter.unusedSectionVars false

variable {F A : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod 2) F] [Fintype A] [DecidableEq A] {m d ℓ t : ℕ} [NeZero m]
  (β : Module.Basis (Fin t) (ZMod 2) F)
  (L : Bool → CL.CLFun (ZMod 2) (Coord m t) ℓ)
  (D : Seed m t → Seed m t → A → A → Bool)
  (R : SyncStrategy (Honest.sourceGame L D).doubled)

def seedAnswer : Answer F A m t d → ParsedAnswer (Seed m t) A (Seed m t)
  | .pauli a => .pauli (project β a)
  | .pair y a => .pair y a
  | .read y yp a => .read y yp a
  | .hide y yp x => .hide y yp x

theorem auxOp_seedAnswer (hL : ∀ w, (L w).SupportedOn univ)
    (q : Honest.AuxQuestion ℓ) (a : Answer F A m t d) :
    Honest.auxOp L D R hL q a = Honest.auxOp L D R hL q (seedAnswer β a) := by
  rcases q with ⟨q,w⟩
  cases q <;> cases a <;> rfl

theorem pauliOp_zero_or_seed (hm : m ∣ Fintype.card F) (W : QLD.Bas)
    (a : Answer F A m t d) :
    pauliOp β L D R hm (.pauli W) a = 0 ∨ ∃ x, a = .pauli (.pauliAns x) := by
  cases a with
  | pauli a =>
    cases a with
    | pauliAns x => exact Or.inr ⟨x,rfl⟩
    | val x | apoly x | dpoly x | bit x | bitPair x | bitTriple x =>
      exact Or.inl (pauliOp_wrong β L D R hm W _ rfl)
  | pair y a | read y yp a | hide y yp x => exact Or.inl rfl

theorem anchor_check (p : QLD.Ty) (q : Honest.AuxQuestion ℓ)
    (DP : QLD.Ty → QLD.Ty → QLD.Answer F m d → QLD.Answer F m d → Bool)
    (x : QLD.Honest.Register F m) (b : Answer F A m t d) :
    TypedPredicate.check L (.pauli .X) (.pauli .Z) (project β) D DP
      (.inl p) (.inr q) (.pauli (.pauliAns x)) b =
    TypedPredicate.check L (.pauli .X) (.pauli .Z) id D (fun _ _ _ _ => true)
      (.inl p) (.inr q) (.pauli (Weyl.binEquiv β x)) (seedAnswer β b) := by
  rcases q with ⟨q,w⟩
  cases q <;> cases b <;>
    simp [TypedPredicate.check, TypedPredicate.fits, TypedPredicate.directed,
      seedAnswer, project] <;> congr 1
  all_goals by_cases hp : p = .pauli .Z <;> simp [hp]

theorem anchor_check_swap (p : QLD.Ty) (q : Honest.AuxQuestion ℓ)
    (DP : QLD.Ty → QLD.Ty → QLD.Answer F m d → QLD.Answer F m d → Bool)
    (a b : Answer F A m t d) :
    TypedPredicate.check L (.pauli .X) (.pauli .Z) (project β) D DP (.inl p) (.inr q) a b =
    TypedPredicate.check L (.pauli .X) (.pauli .Z) (project β) D DP (.inr q) (.inl p) b a := by
  simp [TypedPredicate.check, Bool.and_comm, Bool.and_left_comm]

theorem anchor_X_commute (hβ : LowDegree.IsSelfDualBasis β) (hm : m ∣ Fintype.card F)
    (hL : ∀ w, (L w).SupportedOn univ) (w : Bool) (k : Fin ℓ) (hk : k.val = 0)
    (a b : Answer F A m t d) :
    Commute (pauliOp β L D R hm (.pauli .X) a) (auxOp L D R hL (.hide k,w) b) := by
  rcases pauliOp_zero_or_seed β L D R hm .X a with ha | ⟨x,rfl⟩
  · rw [ha]; exact Commute.zero_left _
  rw [pauliOp_X _ _ _ _ hβ, auxOp, auxOp_seedAnswer β]
  have hc := Honest.parsedPauliX_hide_commute L D R w (hL w)
    (.pauli (Weyl.binEquiv β x)) (seedAnswer β b)
  change Commute (aOp (HB := Fin 2) (Honest.pauliXOp L D R (Weyl.binEquiv β x)))
    (aOp (HB := Fin 2) (Honest.parsedHideOp L D R w k.val (hL w) (seedAnswer β b)))
  rw [hk]
  change _ * _ = _ * _
  rw [← aOp_mul, ← aOp_mul]
  exact congrArg (aOp (HB := Fin 2)) hc.eq

theorem anchor_Z_commute (hβ : LowDegree.IsSelfDualBasis β) (hm : m ∣ Fintype.card F)
    (hL : ∀ w, (L w).SupportedOn univ) (w : Bool) (a b : Answer F A m t d) :
    Commute (pauliOp β L D R hm (.pauli .Z) a) (auxOp L D R hL (.sample,w) b) := by
  rcases pauliOp_zero_or_seed β L D R hm .Z a with ha | ⟨x,rfl⟩
  · rw [ha]; exact Commute.zero_left _
  rw [pauliOp_Z _ _ _ _ hβ, auxOp, auxOp_seedAnswer β]
  have hc := Honest.parsedPauliZ_sample_commute L D R w (.pauli (Weyl.binEquiv β x)) (seedAnswer β b)
  change _ * _ = _ * _
  rw [← aOp_mul, ← aOp_mul]
  exact congrArg (aOp (HB := Fin 2)) hc.eq

theorem anchor_X_reject (hβ : LowDegree.IsSelfDualBasis β) (hm : m ∣ Fintype.card F)
    (hL : ∀ w, (L w).SupportedOn univ) (w : Bool) (k : Fin ℓ) (hk : k.val = 0)
    (DP : QLD.Ty → QLD.Ty → QLD.Answer F m d → QLD.Answer F m d → Bool)
    (a b : Answer F A m t d)
    (hr : TypedPredicate.check L (.pauli .X) (.pauli .Z) (project β) D DP
      (.inl (.pauli .X)) (.inr (.hide k,w)) a b = false) :
    pauliOp β L D R hm (.pauli .X) a * auxOp L D R hL (.hide k,w) b = 0 := by
  rcases pauliOp_zero_or_seed β L D R hm .X a with ha | ⟨x,rfl⟩
  · rw [ha, zero_mul]
  rw [anchor_check] at hr
  have hz := Honest.parsedPauliX_hide_reject_zero L D R (.pauli .X : QLD.Ty)
    (.pauli .Z) (fun _ _ _ _ => true) w k hk (hL w) (.pauli (Weyl.binEquiv β x)) (seedAnswer β b) hr
  rw [pauliOp_X _ _ _ _ hβ, auxOp, auxOp_seedAnswer β, ← aOp_mul]
  change aOp (HB := Fin 2) (Honest.pauliXOp L D R (Weyl.binEquiv β x) *
    Honest.parsedHideOp L D R w k.val (hL w) (seedAnswer β b)) = 0
  rw [hk]
  exact (congrArg (aOp (HB := Fin 2)) hz).trans aOp_zero

theorem anchor_Z_reject (hβ : LowDegree.IsSelfDualBasis β) (hm : m ∣ Fintype.card F)
    (hL : ∀ w, (L w).SupportedOn univ) (w : Bool)
    (DP : QLD.Ty → QLD.Ty → QLD.Answer F m d → QLD.Answer F m d → Bool)
    (a b : Answer F A m t d)
    (hr : TypedPredicate.check L (.pauli .X) (.pauli .Z) (project β) D DP
      (.inl (.pauli .Z)) (.inr (.sample,w)) a b = false) :
    pauliOp β L D R hm (.pauli .Z) a * auxOp L D R hL (.sample,w) b = 0 := by
  rcases pauliOp_zero_or_seed β L D R hm .Z a with ha | ⟨x,rfl⟩
  · rw [ha, zero_mul]
  rw [anchor_check] at hr
  have hz := Honest.parsedPauliZ_sample_reject_zero L D R (.pauli .X : QLD.Ty)
    (.pauli .Z) (fun _ _ _ _ => true) w (.pauli (Weyl.binEquiv β x)) (seedAnswer β b) hr
  rw [pauliOp_Z _ _ _ _ hβ, auxOp, auxOp_seedAnswer β, ← aOp_mul]
  exact (congrArg (aOp (HB := Fin 2)) hz).trans aOp_zero

end MIPRE.Introspection.BinaryComplete
end

end

/- MIPRE.Background.Introspection.BinarySampled -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Every edge of the full introspection graph has perfect honest play -/

noncomputable section
namespace MIPRE.Introspection.BinaryComplete
open Matrix Finset Classical
set_option linter.unusedSectionVars false

variable {F A : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod 2) F] [Fintype A] [DecidableEq A] {m d ℓ t : ℕ} [NeZero m]
  (β : Module.Basis (Fin t) (ZMod 2) F)
  (L : Bool → CL.CLFun (ZMod 2) (Coord m t) ℓ)
  (D : Seed m t → Seed m t → A → A → Bool)
  (R : SyncStrategy (Honest.sourceGame L D).doubled)

def sampleOp (hm : m ∣ Fintype.card F) (hL : ∀ w, (L w).SupportedOn univ)
    (c : QLD.Content F m) : QuestionType QLD.Ty ℓ → Answer F A m t d →
      Matrix (Space L D R) (Space L D R) ℂ
  | .inl p => pauliOp β L D R hm (c.question hm p)
  | .inr q => auxOp L D R hL q

def sampleCheck (hm : m ∣ Fintype.card F) (c : QLD.Content F m) :=
  TypedPredicate.check L (.pauli .X : QLD.Ty) (.pauli .Z) (project β) D
    (fun p q => QLD.accepts hm (c.question hm p) (c.question hm q) (d := d))

theorem pauli_pair_commute (hm : m ∣ Fintype.card F) (c : QLD.Content F m)
    (p q : QLD.Ty) (h : QLD.adj p q = true) (a b : Answer F A m t d) :
    Commute (pauliOp β L D R hm (c.question hm p) a)
      (pauliOp β L D R hm (c.question hm q) b) := by
  cases a <;> cases b <;>
    simp only [pauliOp, Honest.parsedPauliOp, Commute.zero_left, Commute.zero_right]
  change _ * _ = _ * _
  rw [← pauliLift_mul, ← pauliLift_mul]
  exact congrArg (pauliLift β L D R) (QLD.Honest.answerOp_sampled_commute hm c p q h _ _).eq

theorem pauli_pair_reject (hm : m ∣ Fintype.card F) (hd : 1 ≤ d) (c : QLD.Content F m)
    (p q : QLD.Ty) (h : QLD.adj p q = true) (a b : Answer F A m t d)
    (hr : sampleCheck β L D hm c (.inl p) (.inl q) a b = false) :
    pauliOp β L D R hm (c.question hm p) a * pauliOp β L D R hm (c.question hm q) b = 0 := by
  cases a <;> cases b <;> simp only [pauliOp, Honest.parsedPauliOp, zero_mul, mul_zero]
  rename_i a b
  rw [← pauliLift_mul]
  apply (congrArg (pauliLift β L D R) ?_).trans (pauliLift_zero β L D R)
  by_cases ht : p = q
  · subst q
    by_cases hab : a = b
    · subst b
      apply QLD.Honest.answerOp_sampled_reject hm hd c p p h a a
      simpa [sampleCheck, TypedPredicate.check, TypedPredicate.fits, TypedPredicate.directed] using hr
    · exact (QLD.Honest.answerOp_isPVM hm _).orthogonal hab
  · apply QLD.Honest.answerOp_sampled_reject hm hd c p q h a b
    simpa [sampleCheck, TypedPredicate.check, TypedPredicate.fits, TypedPredicate.directed, ht] using hr

theorem sampleOp_commute (hβ : LowDegree.IsSelfDualBasis β) (hm : m ∣ Fintype.card F) (hL : ∀ w, (L w).SupportedOn univ)
    (hR : R.IsPCC) (c : QLD.Content F m) (p q : QuestionType QLD.Ty ℓ)
    (h : TypeGraph.Adj QLD.adj (.pauli .X) (.pauli .Z) p q) (a b : Answer F A m t d) :
    Commute (sampleOp β L D R hm hL c p a) (sampleOp β L D R hm hL c q b) := by
  cases p with
  | inl p =>
    cases q with
    | inl q => exact pauli_pair_commute β L D R hm c p q (Complete.pauli_adj p q h) a b
    | inr q =>
      obtain ⟨q,w⟩ := q
      rcases (TypeGraph.adj_pauli_aux_iff QLD.adj (.pauli .X) (.pauli .Z) p q w).mp h with
        ⟨rfl,k,rfl,hk⟩ | ⟨rfl,rfl⟩
      · exact anchor_X_commute β L D R hβ hm hL w k hk a b
      · exact anchor_Z_commute β L D R hβ hm hL w a b
  | inr p =>
    cases q with
    | inl q =>
      have hs := TypeGraph.symmetric QLD.adj (.pauli .X) (.pauli .Z) _ _ h
      obtain ⟨p,w⟩ := p
      rcases (TypeGraph.adj_pauli_aux_iff QLD.adj (.pauli .X) (.pauli .Z) q p w).mp hs with
        ⟨rfl,k,rfl,hk⟩ | ⟨rfl,rfl⟩
      · exact (anchor_X_commute β L D R hβ hm hL w k hk b a).symm
      · exact (anchor_Z_commute β L D R hβ hm hL w b a).symm
    | inr q =>
      change _ * _ = _ * _
      simp only [sampleOp, auxOp, ← aOp_mul]
      exact congrArg (aOp (HB := Fin 2))
        (Honest.auxOp_commute L D R hL hR QLD.adj (.pauli .X) (.pauli .Z) p q h a b).eq

theorem sampleOp_reject (hβ : LowDegree.IsSelfDualBasis β) (hm : m ∣ Fintype.card F) (hd : 1 ≤ d)
    (hL : ∀ w, (L w).SupportedOn univ) (hR : R.IsPCC) (hval : R.value = 1)
    (c : QLD.Content F m) (p q : QuestionType QLD.Ty ℓ)
    (h : TypeGraph.Adj QLD.adj (.pauli .X) (.pauli .Z) p q) (a b : Answer F A m t d)
    (hr : sampleCheck β L D hm c p q a b = false) :
    sampleOp β L D R hm hL c p a * sampleOp β L D R hm hL c q b = 0 := by
  cases p with
  | inl p =>
    cases q with
    | inl q => exact pauli_pair_reject β L D R hm hd c p q (Complete.pauli_adj p q h) a b hr
    | inr q =>
      obtain ⟨q,w⟩ := q
      rcases (TypeGraph.adj_pauli_aux_iff QLD.adj (.pauli .X) (.pauli .Z) p q w).mp h with
        ⟨rfl,k,rfl,hk⟩ | ⟨rfl,rfl⟩
      · exact anchor_X_reject β L D R hβ hm hL w k hk _ a b hr
      · exact anchor_Z_reject β L D R hβ hm hL w _ a b hr
  | inr p =>
    cases q with
    | inl q =>
      rw [(sampleOp_commute β L D R hβ hm hL hR c _ _ h a b).eq]
      have hr' : sampleCheck β L D hm c (.inl q) (.inr p) b a = false := by
        change TypedPredicate.check _ _ _ _ _ _ _ _ _ _ = false
        rwa [anchor_check_swap]
      have hs := TypeGraph.symmetric QLD.adj (.pauli .X) (.pauli .Z) _ _ h
      obtain ⟨p,w⟩ := p
      rcases (TypeGraph.adj_pauli_aux_iff QLD.adj (.pauli .X) (.pauli .Z) q p w).mp hs with
        ⟨rfl,k,rfl,hk⟩ | ⟨rfl,rfl⟩
      · exact anchor_X_reject β L D R hβ hm hL w k hk _ b a hr'
      · exact anchor_Z_reject β L D R hβ hm hL w _ b a hr'
    | inr q =>
      simp only [sampleOp, auxOp, ← aOp_mul]
      exact (congrArg (aOp (HB := Fin 2))
        (Honest.auxOp_reject_zero L D R hL hR hval QLD.adj (.pauli .X) (.pauli .Z)
          (project β) _ p q h a b hr)).trans aOp_zero

end MIPRE.Introspection.BinaryComplete
end

end


