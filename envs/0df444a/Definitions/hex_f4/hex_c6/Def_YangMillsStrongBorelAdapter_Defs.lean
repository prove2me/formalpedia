-- Prove2me | Definitions.hex_f4.hex_c6.Def_YangMillsStrongBorelAdapter_Defs
-- name    : YangMillsStrongBorelAdapter_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-18T10:28:22.093829+00:00
-- url     : https://prove2.me/theorems/f4c67da2-a8b5-593c-b4df-1b3723bff494
-- title:
--   Canonical strong Borel spectral adapter
-- statement:
--   For a complex Hilbert space $H$ and a real projection-valued measure $P$, assume that every scalar spectral measure vanishes on $(-\infty,0)$. This bundle constructs a strong Borel spectral datum from $P$, using the canonical nonnegative-sector Laplace spectral semigroup. Unconditional countable additivity follows from orthogonality of the projections and is not supplied as an extra premise.
--
--   The projection field is definitionally $P(S)$ and the scalar measure attached to $x$ is the genuine PVM scalar measure $\nu_x$. Its normalization is inherited from the PVM, namely
--
--   $$\nu_x(\mathbb R)=\operatorname{ENNReal.ofReal}(\lVert x\rVert^2).$$
--
--   The nonnegative-support hypothesis is explicit. Neither a spectral gap nor a physical Yang–Mills construction is posited, and the old all-set spectral-data interface is left unchanged.
-- source:
--   Directly checked adaptor assembly in prove2me_workspace/Definitions/Def_YangMillsStrongBorelAdapter_Defs.lean, together with the previously published Borel interface YangMillsBorelSpectral_Defs and orthogonal PVM countable-additivity result. Underlying real-PVM framework: Ezzeri Esa, lean-spectral-theory, revision d19e279f0ab244657f02ce678e8d67fa69e2f407, https://github.com/savarin/lean-spectral-theory/tree/d19e279f0ab244657f02ce678e8d67fa69e2f407/Spectral/PVM . Local source lineage: results/yang-mills-open-frontiers/checks/BorelAdapter.lean and StrongAdditivity.lean. This is an assembly of already verified analytical constituents, not a claim of a new physical mass estimate.

import Definitions.hex_a6.hex_ff.Def_YangMillsBorelSpectral_Defs
import Theorems.hex_a5.hex_27.Thm_YangMills_SpectralAudit_PvmBridge_proj_hasSum_iff

namespace YangMills.SpectralAudit.PVM.MeasurableProposal

open scoped BigOperators ComplexConjugate ComplexOrder
open Filter Topology Set MeasureTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
noncomputable section

/-- Canonical strong Borel data from a real PVM with nonnegative scalar support.
Unconditional countable additivity is proved by the orthogonal-family upgrade;
there is no extra `HasSum` premise. -/
noncomputable def strongOfPVMSpectral [CompleteSpace H] (p : PVM H)
    (hsupport : ∀ x, p.scalarMeasure x (Iio 0) = 0) : StrongData H :=
  strongOfPVM p (canonicalSemigroup p)
    (fun u hmeas hpair x =>
      (YangMills.SpectralAudit.PvmBridge.proj_hasSum_iff p u hmeas hpair x).2
        (p.countably_additive u hmeas hpair x))
    hsupport (by
      intro x t ht
      rw [canonicalSemigroup_eq p ht, YangMills.SpectralAudit.PvmBridge.spectralLaplace]
      exact YangMills.SpectralAudit.PvmBridge.inner_integral_nonnegativeLaplaceKernel_self
        p x ht (hsupport x))

/-- The canonical adapter retains the implementing projection assignment. -/
lemma strongOfPVMSpectral_proj [CompleteSpace H] (p : PVM H)
    (hsupport : ∀ x, p.scalarMeasure x (Iio 0) = 0) :
    (strongOfPVMSpectral p hsupport).E = p.proj := rfl

/-- The canonical adapter retains the genuine scalar spectral measures. -/
lemma strongOfPVMSpectral_scalarMeasure [CompleteSpace H] (p : PVM H)
    (hsupport : ∀ x, p.scalarMeasure x (Iio 0) = 0) :
    (strongOfPVMSpectral p hsupport).μ = p.scalarMeasure := rfl

/-- Its normalization is the genuine PVM norm-square normalization, not a
normalization field stipulated in an abstract data structure. -/
lemma strongOfPVMSpectral_measure_univ [CompleteSpace H] (p : PVM H)
    (hsupport : ∀ x, p.scalarMeasure x (Iio 0) = 0) (x : H) :
    (strongOfPVMSpectral p hsupport).μ x Set.univ = ENNReal.ofReal (‖x‖ ^ 2) := by
  change p.scalarMeasure x Set.univ = ENNReal.ofReal (‖x‖ ^ 2)
  exact p.scalarMeasure_univ x

end
end YangMills.SpectralAudit.PVM.MeasurableProposal


