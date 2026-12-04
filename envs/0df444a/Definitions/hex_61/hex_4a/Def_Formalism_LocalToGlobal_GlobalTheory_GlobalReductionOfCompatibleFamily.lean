-- Prove2me | Definitions.hex_61.hex_4a.Def_Formalism_LocalToGlobal_GlobalTheory_GlobalReductionOfCompatibleFamily
-- name    : Formalism_LocalToGlobal_GlobalTheory_GlobalReductionOfCompatibleFamily
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T10:17:27.616607+00:00
-- url     : https://prove2.me/theorems/614a1e64-64eb-5219-b621-83447731b696
-- title:
--   Global Reduction Of Compatible Family
-- statement:
--   Definitions and structural lemmas for Global Reduction Of Compatible Family, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GlobalReductionOfCompatibleFamily.lean

import Definitions.hex_3e.hex_fd.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkPk
import Definitions.hex_14.hex_f0.Def_Formalism_LocalToGlobal_UnitaryNorms_MemFIffReal
import Definitions.hex_f8.hex_85.Def_Formalism_LocalToGlobal_HermitianColumns_StarConj
import Definitions.hex_51.hex_4d.Def_Formalism_LocalToGlobal_HermitianForms_FormsTied
import Definitions.hex_c7.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_Lemmas
import Definitions.hex_01.hex_d2.Def_Formalism_LocalToGlobal_GlobalTheory_BaseLatticeConventionOfFlags
import Definitions.hex_a0.hex_67.Def_Formalism_LocalToGlobal_GlobalTheory_LinkTiesOm
import Definitions.hex_bc.hex_d4.Def_Formalism_LocalToGlobal_GlobalTheory_LinkTiesTh
import Definitions.hex_4b.hex_2b.Def_Formalism_LocalToGlobal_GlobalTheory_NormSqLatticeFunctionEq
import Definitions.hex_19.hex_0f.Def_Formalism_LocalToGlobal_GlobalTheory_PowFourLtCeilThresholdPrime
import Definitions.hex_5d.hex_70.Def_Formalism_LocalToGlobal_GlobalTheory_PlacesP
import Definitions.hex_b2.hex_4e.Def_Formalism_LocalToGlobal_GlobalTheory_BaseLatticeConventionOfHermitian
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.MainNotions.Lnk NumberField
structure GlobalObj (D : D7) where

  host : Formalism.L2.Host.HostTied D

  herm : Formalism.L2.Herm.FullTied D

  forms : ∀ u : D.what₂.Word, Formalism.L2.Forms.FormsTied D u
structure CurveObj (D : D7) where
  δ : ℂ
  delta_pow_twelve_eq_discr : TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D D.host.ccK δ
  χ : TaylorLogMetric.IdE D → ℂ
  chi : TaylorLogMetric.IsChi D χ
  e : TaylorLogMetric.FamE D
  M : IntermediateField ℚ ℂ
  [nf : NumberField M]
  eL : D.what₂.LL ≃+* M
  emb : ∀ y, ((eL y : M) : ℂ) = D.what₂.embLL y
  d : D.what₂.Tau → M
  gen : ∀ τ, TaylorLogMetric.ellT D M τ = Submodule.span (𝓞 M) {d τ}
attribute [instance] CurveObj.nf
structure GlobalObjF {eps : ℝ} (Fm : FamP eps) where
  T : ∀ x (i : Fm.Ix x), GlobalObj (Fm.D x i)
  K : ∀ x (i : Fm.Ix x), CurveObj (Fm.D x i)
structure CurveTies (D : D7) (K : CurveObj D) : Prop where
  om : ∀ τ (s : D.what₂.LL →+* ℂ), D.gx.Om τ s =
    (Real.pi * ‖conjOf K.eL s (K.d τ)‖ ^ 2 / TaylorLogMetric.area (TaylorLogMetric.lamConj K.M (conjOf K.eL s) (TaylorLogMetric.lamOf D D.host.ccK K.δ)))⁻¹
  thOne : ∀ s : D.what₂.LL →+* ℂ, ∃ G, IsTheta0 D.host.d (TaylorLogMetric.lamConj K.M (conjOf K.eL s) (TaylorLogMetric.lamOf D D.host.ccK K.δ)) G ∧
    D.gx.thOne s ^ 2 = normSq1 (TaylorLogMetric.lamConj K.M (conjOf K.eL s) (TaylorLogMetric.lamOf D D.host.ccK K.δ)) G
  thFree : ∀ (u : D.what₂.Word) (i : ℕ), i < D.R.m → ∀ (c : (D.mem u).C.cls i) (c' : (D.mem u).C.cls (i + 1)),
    ∃ (L : Submodule (𝓞 D.host.E) (Fin (D.R.N i) → D.host.E))
      (L' : Submodule (𝓞 D.host.E) (Fin (D.R.N (i + 1)) → D.host.E)),
      TaylorLogMetric.admitted D (D.R.N i) (D.R.N (i + 1)) L L' ∧ TaylorLogMetric.CoefIn D (K.e (D.R.N i) (D.R.N (i + 1)) L L') K.M ∧
      ∀ s : D.what₂.LL →+* ℂ,
        (D.fm u).thFree i s c c' ^ 2 = normConj D K.δ K.e K.M (conjOf K.eL s) (D.R.N i) (D.R.N (i + 1)) L L'
structure GlobalTiesF {eps : ℝ} {Fm : FamP eps} (O : GlobalObjF Fm) : Prop where
  real : ∀ x (i : Fm.Ix x), Formalism.L2.Theta.RealTied (Fm.D x i)
  curve : ∀ x (i : Fm.Ix x), CurveTies (Fm.D x i) (O.K x i)
  extra : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), Formalism.L2.Herm.ExtraTied (O.T x i).herm (Fm.ex x hx i)
structure GlobalChoicesF {eps : ℝ} {Fm : FamP eps} (O : GlobalObjF Fm) : Prop where
  dataIn : ∀ x (i : Fm.Ix x), TaylorLogMetric.DataIn (Fm.D x i) (TaylorLogMetric.tor0 (Fm.D x i) (Fm.D x i).host.ccK (O.K x i).δ) (O.K x i).M
  kRat : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, flipTwoThree.adm7 (Fm.D x i)
structure CurveClaims (D : D7) (C : ℝ) (K : CurveObj D) : Prop where
  cl22 : Cl22 D C D.host.ccK K.δ K.χ K.e
  thPow : GL3Theta.thPow D D.host.ccK K.δ K.e
structure PendClaims (D : D7) : Prop where

  colVal : flipTwoThree.adm3 D → ∀ u, Nonempty (flipTwoThree.ColVal D u)

  UpDownIncidenceInverse : ∀ u, product_first_zeroth_parts.UpDownIncidenceInverse D u

  admT : ∀ u, product_first_zeroth_parts.admT D u

  br : ∀ u, ∃ P : product_first_zeroth_parts.Pend D u, product_first_zeroth_parts.ArchimedeanSignatureMatching P
structure GlobalClaimsF {eps : ℝ} {Fm : FamP eps} (O : GlobalObjF Fm) (C : ℝ) : Prop where
  curve : ∀ x (i : Fm.Ix x), CurveClaims (Fm.D x i) C (O.K x i)
  pend : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, PendClaims (Fm.D x i)
def GlobalTiedF {eps : ℝ} (Fm : FamP eps) (C : ℝ) : Prop :=
  ∃ O : GlobalObjF Fm, GlobalTiesF O ∧ GlobalChoicesF O ∧ GlobalClaimsF O C
end Formalism.L2.GlobalTheoryTheory
end


