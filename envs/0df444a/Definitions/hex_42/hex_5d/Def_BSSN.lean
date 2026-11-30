-- Prove2me | Definitions.hex_42.hex_5d.Def_BSSN
-- name    : BSSN
-- status  : Definition
-- author  : @LG
-- created : 2026-11-27T13:27:29.679969+00:00
-- url     : https://prove2.me/theorems/425d59a5-2556-48f9-a3e3-b9bea78fa3ca
-- title:
--   The auxiliary-variable core of BSSN: the Einstein contraction, the trace/traceless split A_ij = K_ij − (1/3) γ_ij K, and the contractions K_ij K^ij and A_ij A^ij
-- statement:
--   The auxiliary-variable core of the BSSN formalism as a concrete algebraic framework at one spatial point.  Data (structure BSSNData): the spatial metric gamma, a positive definite 3x3 real matrix (the source's gamma_ij, the Riemannian metric of the slices), and the extrinsic curvature K (the source's K_ij), taken symmetric.  Bookkeeping per the source: Einstein notation with repeated indices summed, and tensors written without indices denoting traces - the central definition is the Einstein contraction gTrace gamma A = gamma^ij A_ij with both indices raised by the inverse metric.  Derived definitions: traceK D = gamma^ij K_ij (the source's scalar K), the auxiliary variable Aij D = K_ij - (1/3) gamma_ij K, and the quadratic contractions KijKij D = K_ij K^ij and AijSq D = A_ij A^ij (in trace form tr(gamma^-1 K gamma^-1 K^T), with a proven lemma identifying the Einstein reading).  Proven toolkit: symmetry of gamma and gamma^-1 from positive definiteness, invertibility, linearity of the contraction in each slot, the transpose identity gTrace gamma A^T = gTrace gamma A, and the dimension identity gamma^ij gamma_ij = 3.
-- source:
--   Wikipedia, BSSN formalism, https://en.wikipedia.org/wiki/BSSN_formalism (source of the quoted statements, reproduced verbatim in the definition file)

import Mathlib

/-!
The BSSN formalism — the auxiliary-variable (trace/traceless) decomposition of the
ADM extrinsic curvature, formalized as a concrete algebraic framework of 3x3 real
matrices at a single spatial point.

Source: Wikipedia, *BSSN formalism*, https://en.wikipedia.org/wiki/BSSN_formalism .
Exact source statements:

"The BSSN formalism (Baumgarte, Shapiro, Shibata, Nakamura formalism) is a formalism of
general relativity that was developed by Thomas W. Baumgarte, Stuart L. Shapiro, Masaru
Shibata and Takashi Nakamura between 1987 and 1999."  "It is a modification of the ADM
formalism developed during the 1950s."  "The ADM formalism is a Hamiltonian formalism
that does not permit stable and long-term numerical simulations. In the BSSN formalism,
the ADM equations are modified by introducing auxiliary variables."

The derivation the source presents starts from the ADM split
"ds2=−(α2−βiβi)dt2+2βidtdxi+γijdxidxj", with the Hamiltonian constraint
"R−KijKij+K2=0", the momentum constraint "DiKji−DjK=0", and the evolution equations
"∂∂tγij=−2αKij+Diβj+Djβi" and
"∂∂tKij=α(Rij+KKij−2KijKjℓ)−DiDjα+(Djβm)Kmi+(Diβm)Kmj+βmDmKij", for the vacuum
equations "Gab=0".

Scope (disclosed): the source motivates the BSSN modification by "introducing auxiliary
variables" but does not display the full BSSN variable set.  We formalize the canonical
first auxiliary variable — the trace/traceless split A_ij = K_ij − (1/3) γ_ij K with
K = γ^ij K_ij — together with the facts needed to read the source's equations in
auxiliary variables: the Einstein-notation contraction g^ij A_ij ("Other tensor symbols
written without indices represent the trace of the corresponding tensor such as
π=gijπij"), the trace-3 normalization of the metric contraction, the tracelessness of
the auxiliary variable's sector, the reconstruction K_ij = A_ij + (1/3) γ_ij K, and the
quadratic identity K_ij K^ij = A_ij A^ij + (1/3) K^2 which turns the K-sector
"R−KijKij+K2=0" of the Hamiltonian constraint into its auxiliary-variable form.
Everything requiring the covariant derivative D_i (the momentum constraint, the shift
terms D_iβ_j, the K_ij evolution equation), the Ricci scalar R, the conformal BSSN
variables (conformal metric, conformal factor, conformal connection functions), the
BSSN evolution system, stability analysis, or simulations is out of scope.
-/

namespace BSSN

open scoped Matrix

/-- ADM/BSSN kinematic data at one spatial point: the positive definite spatial metric
`gamma` (a Riemannian 3-metric, the source's γij on the slices) and the extrinsic
curvature `K` (the source's Kij). -/
structure BSSNData where
  gamma : Matrix (Fin 3) (Fin 3) ℝ
  K : Matrix (Fin 3) (Fin 3) ℝ
  hgamma_pd : gamma.PosDef
  hKsymm : K.IsSymm

lemma gamma_symm (D : BSSNData) : D.gamma.IsSymm := by
  have h := D.hgamma_pd.isHermitian
  rw [Matrix.IsSymm]
  ext i j
  simpa using (congrFun (congrFun h j) i).symm

lemma gamma_det_isUnit (D : BSSNData) : IsUnit D.gamma.det :=
  (Matrix.isUnit_iff_isUnit_det D.gamma).mp D.hgamma_pd.isUnit

lemma gamma_inv_mul_self (D : BSSNData) : D.gamma⁻¹ * D.gamma = 1 :=
  Matrix.nonsing_inv_mul D.gamma (gamma_det_isUnit D)

lemma gamma_mul_inv_self (D : BSSNData) : D.gamma * D.gamma⁻¹ = 1 :=
  Matrix.mul_nonsing_inv D.gamma (gamma_det_isUnit D)

lemma gamma_inv_symm (D : BSSNData) : D.gamma⁻¹.IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, Matrix.IsSymm.eq (gamma_symm D)]

/-- The Einstein-notation contraction γ^ij A_ij (both indices raised with the inverse
metric and summed) — the source's trace convention "π=gijπij". -/
noncomputable def gTrace (γ : Matrix (Fin 3) (Fin 3) ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∑ i, ∑ j, γ⁻¹ i j * A i j

/-- The trace of the extrinsic curvature, K = γ^ij K_ij (the source's "K2" uses this
scalar K). -/
noncomputable def traceK (D : BSSNData) : ℝ := gTrace D.gamma D.K

/-- The auxiliary variable: the traceless part of the extrinsic curvature,
A_ij = K_ij − (1/3) γ_ij K. -/
noncomputable def Aij (D : BSSNData) : Matrix (Fin 3) (Fin 3) ℝ :=
  D.K - (1/3 : ℝ) • (traceK D) • D.gamma

/-- The contraction K_ij K^ij, in trace form tr(γ⁻¹ K γ⁻¹ Kᵀ). -/
noncomputable def KijKij (D : BSSNData) : ℝ :=
  (D.gamma⁻¹ * D.K * D.gamma⁻¹ * D.Kᵀ).trace

/-- The contraction A_ij A^ij for the auxiliary variable, in trace form
tr(γ⁻¹ A γ⁻¹ Aᵀ). -/
noncomputable def AijSq (D : BSSNData) : ℝ :=
  (D.gamma⁻¹ * Aij D * D.gamma⁻¹ * (Aij D)ᵀ).trace

lemma gTrace_eq_trace_of_symm {γ A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) :
    gTrace γ A = (γ⁻¹ * A).trace := by
  rw [gTrace, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [Matrix.IsSymm.apply hA]

lemma gTrace_transpose {γ A : Matrix (Fin 3) (Fin 3) ℝ} (hγs : γ.IsSymm)
    (hA : A.IsSymm) : gTrace γ Aᵀ = gTrace γ A := by
  have hinvs : γ⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, Matrix.IsSymm.eq hγs]
  have hAsymmT : (Aᵀ).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_transpose]
    exact hA.symm
  have h1 : (γ⁻¹ * Aᵀ)ᵀ = A * γ⁻¹ := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun k _ => by
      rw [Matrix.IsSymm.apply hinvs]
      ring
  rw [gTrace_eq_trace_of_symm hAsymmT, gTrace_eq_trace_of_symm hA,
    ← Matrix.trace_transpose, h1, Matrix.trace_mul_comm]

lemma gTrace_add {γ : Matrix (Fin 3) (Fin 3) ℝ} (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    gTrace γ (A + B) = gTrace γ A + gTrace γ B := by
  simp only [gTrace, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma gTrace_sub {γ : Matrix (Fin 3) (Fin 3) ℝ} (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    gTrace γ (A - B) = gTrace γ A - gTrace γ B := by
  simp only [gTrace, Matrix.sub_apply, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma gTrace_smul {γ : Matrix (Fin 3) (Fin 3) ℝ} (c : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    gTrace γ (c • A) = c * gTrace γ A := by
  simp only [gTrace, Matrix.smul_apply, smul_eq_mul]
  have hterm : ∀ i : Fin 3, (∑ j, γ⁻¹ i j * (c * A i j)) = c * ∑ j, γ⁻¹ i j * A i j := by
    intro i
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [hterm, Finset.mul_sum]

/-- The metric contraction γ^ij γ_ij equals 3 — the dimension of the spatial slices. -/
lemma gTrace_gamma (D : BSSNData) : gTrace D.gamma D.gamma = 3 := by
  rw [gTrace_eq_trace_of_symm (gamma_symm D), gamma_inv_mul_self D, Matrix.trace_one]
  simp

lemma Aij_symm (D : BSSNData) : (Aij D).IsSymm := by
  show (D.K - (1/3 : ℝ) • (traceK D) • D.gamma)ᵀ = D.K - (1/3 : ℝ) • (traceK D) • D.gamma
  rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul, D.hKsymm.eq,
    (gamma_symm D).eq]

lemma KijKij_eq_einstein (D : BSSNData) :
    KijKij D = ∑ i, ∑ j, D.K i j * (D.gamma⁻¹ * D.K * D.gamma⁻¹) i j := by
  rw [KijKij, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end BSSN


