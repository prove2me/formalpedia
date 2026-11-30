-- Prove2me | Definitions.hex_71.hex_bd.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LatticeInclusionOfDecompGlob
-- name    : Formalism_LocalToGlobal_GlobalTheory_GL6_LatticeInclusionOfDecompGlob
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T09:48:41.319076+00:00
-- url     : https://prove2.me/theorems/71bdfac1-6108-58c8-88b4-2279ceb656d6
-- title:
--   Lattice Inclusion Of Decomp Glob
-- statement:
--   Definitions and structural lemmas for Lattice Inclusion Of Decomp Glob, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/LatticeInclusionOfDecompGlob.lean

import Definitions.hex_15.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_BwAValIntegralNonneg
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Classical
variable (D : D7) (u : D.what₂.Word)
def BwBlock (Tt : FormsTied D u) : Prop :=
  ∀ w, OverT D u w → (D.fm u).seenP w = true → ∀ v, (D.fm u).tauOf w v ∉ tops D →
    ∀ i (hi : i ≤ D.R.m) (c : (D.mem u).C.cls i) (B B' : GL (Fin (D.R.N i)) D.host.E),
      IsLocBasis (D.mem u).A.T (Ld D u i hi c : Set _) B →
      IsLocBasis (D.mem u).A.T (Lk Tt.atT i hi v c : Set _) B' →
      ∀ g ∈ delSq ℤ (D.R.N i) ((D.fm u).lam i ((D.fm u).tauOf w v)),
        (tpow D u (2 * Wt D u ((D.fm u).tauOf w v) + D.R.t) *
            (bwA_N D ((D.fm u).tauOf w v) B B' ((D.fm u).tauOf w v)).det ^
              shiftOf (lamT u i) ((D.fm u).tauOf w v)) •
          Formalism.GradedWeylDivisibility.rowAct ℂ (bwA_N D ((D.fm u).tauOf w v) B B' ((D.fm u).tauOf w v))
            (MvPolynomial.map (Int.castRingHom ℂ) g) ∈
        bwA_span (bwA_Ow D w) le_rfl ((D.fm u).lam i ((D.fm u).tauOf w v)).natW
def bwA_EO (O : Subring ℂ) (N : ℕ) : Submonoid (Matrix (Fin N) (Fin N) ℂ) :=
  Submonoid.closure {g | ∃ (a b : Fin N) (c : ℂ), c ∈ O ∧ g = 1 + Matrix.single b a c}
def BwDecomp (Tt : FormsTied D u) : Prop :=
  ∀ w, OverT D u w → (D.fm u).seenP w = true → ∀ v, (D.fm u).tauOf w v ∉ tops D →
    ∀ i (hi : i ≤ D.R.m) (c : (D.mem u).C.cls i) (B B' : GL (Fin (D.R.N i)) D.host.E),
      IsLocBasis (D.mem u).A.T (Ld D u i hi c : Set _) B →
      IsLocBasis (D.mem u).A.T (Lk Tt.atT i hi v c : Set _) B' →
      ∃ (K₁ K₂ : Matrix (Fin (D.R.N i)) (Fin (D.R.N i)) ℂ) (j : Fin (D.R.N i)) (p x : ℂ),
        K₁ ∈ bwA_EO (bwA_Ow D w) (D.R.N i) ∧ K₂ ∈ bwA_EO (bwA_Ow D w) (D.R.N i) ∧
        p ∈ bwA_Ow D w ∧ p ≠ 0 ∧ x ∈ bwA_Ow D w ∧
        bwA_N D ((D.fm u).tauOf w v) B B' ((D.fm u).tauOf w v) = K₁ * Matrix.diagonal (Function.update 1 j p⁻¹) * K₂ ∧
        tpow D u (2 * Wt D u ((D.fm u).tauOf w v) + D.R.t) *
            (bwA_N D ((D.fm u).tauOf w v) B B' ((D.fm u).tauOf w v)).det ^
              shiftOf (lamT u i) ((D.fm u).tauOf w v) =
          x * p ^ ((D.fm u).lam i ((D.fm u).tauOf w v)).natW ⟨0, D.R.N_pos i⟩
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases


