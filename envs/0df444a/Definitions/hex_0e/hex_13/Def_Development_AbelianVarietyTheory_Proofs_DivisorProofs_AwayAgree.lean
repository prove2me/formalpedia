-- Prove2me | Definitions.hex_0e.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwayAgree
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwayAgree
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T06:45:23.949497+00:00
-- url     : https://prove2.me/theorems/0e13ea84-cbff-52c9-b78e-2a9f6a8edd8b
-- title:
--   Away Agree
-- statement:
--   Definitions and structural lemmas for Away Agree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AwayAgree.lean

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReferenceMetricMulDualEqOne
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_a1.hex_cc.Thm_Formalism_L2_DIV_IsAbsIrrChar_isIntegral
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_4d.hex_d5.Thm_GlobalTheory_ArcPull_IsFibreIso_fam
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename
import Theorems.hex_6d.hex_f1.Thm_GlobalTheory_DvrModel_isIntegral
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_3d.hex_ae.Thm_GlobalTheory_IsAffineQuotient_isIntegral
import Theorems.hex_80.hex_53.Thm_GlobalTheory_Retract_isIntegral
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField MvPolynomial CategoryTheory AlgebraicGeometry
open Formalism.BasicNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4O GlobalTheory.ShFam GlobalTheory.ShFam.Pad
namespace GlobalTheory.EigWhole
variable {D : D7} (O : Setup D)
abbrev Var : Type := DV.Rt D.what₂.Tau O.N ⊕ (Fin (D.R.f * O.N) ⊕ Fin (D.R.f * O.N))
def fam (T : Finset ℕ) (R : ℝ) : Var O → Sym D.host.E →₀ ℤ
  | .inl x => rootSym O.S.Dw (ArIn.ind T) (some R) (DV.tauEmb D x.1) x.2
  | .inr l => wholeSym (ArIn.ind T) (some R) l
def diffPol : MvPolynomial (Var O) ℝ :=
  (C (1 / 2 : ℝ) * ∑ l, X (Sum.inr l) ^ 2 - ∑ x, X (Sum.inl x) ^ 2) *
    rename Sum.inl (curveCl D.what₂.Tau O.N O.j)
def AwayAgree (T : Finset ℕ) (R : ℝ) (c : O.s.Comp) : Prop :=
  ∀ (k : ℕ) (z : Letter O.S.Dw), (letters O.S.Dw)[k]? = some z →
    ∀ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 D.what₂.LL)) (ε : GlobalTheory.TrueGeo.Ext v) (y : GlobalTheory.TrueGeo.AlgPt (O.var c)),
      ¬ resP v ∣ (NumberField.discr D.host.E).natAbs →
      lgOf (O.Φ.C c) (Finsupp.single (ArIn.ind T, some R, .inr k) 1) v ε y =
        lgOf (O.Φ.C c) (Finsupp.single (ArIn.ind T, some R, .inl (z.1, (z.2 : ℕ))) 1) v ε y
end GlobalTheory.EigWhole
namespace GlobalTheory.EigWhole
def RamModel : Prop :=
  ∀ (D : D7) (O : Setup D), O.Core → ∀ B : ℝ, 2 ≤ B → ∀ R : ℝ, 2 ≤ R → ∀ c : O.s.Comp,
    AwayAgree O (Pad.setB O.κ B) R c →
    ∀ (M : GlobalTheory.TrueGeo.Model (O.var c)) (L : Var O → GlobalTheory.HermLB M.p) (m : ℕ+)
      (Ψ : MvPolynomial (Var O) ℝ →ₗ[ℝ] ℝ),
      (∀ i, (adlOf (O.Φ.C c) (O.met.hm c) (fam O (Pad.setB O.κ B) R i)).Induced M (L i) m 0) →
      (haveI := M.ar.isIntegral; GlobalTheory.ArInt.IsArFun L (O.var c).dim Ψ) →
      Ψ (diffPol O) = 0
end GlobalTheory.EigWhole
end


