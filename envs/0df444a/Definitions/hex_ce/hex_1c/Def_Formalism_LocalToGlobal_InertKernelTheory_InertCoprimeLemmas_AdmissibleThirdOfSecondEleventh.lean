-- Prove2me | Definitions.hex_ce.hex_1c.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AdmissibleThirdOfSecondEleventh
-- name    : Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AdmissibleThirdOfSecondEleventh
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T01:05:42.024538+00:00
-- url     : https://prove2.me/theorems/ce1c38eb-907b-5c59-8fd7-07246a7185a0
-- title:
--   Admissible Third Of Second Eleventh
-- statement:
--   Definitions and structural lemmas for Admissible Third Of Second Eleventh, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AdmissibleThirdOfSecondEleventh.lean

import Definitions.hex_fe.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementLoc
import Definitions.hex_55.hex_71.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_RestEntOf
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf Formalism.L2.PairingIndexBounds.PowerSeriesNecessity Finset
attribute [local instance] Formalism.L2.G.Pend.wittFractionAlgebraCp
namespace Formalism.L2.KerInert.Ent
variable {p : ℕ} [Fact p.Prime]
def GeP {τ : Type} (a : MvPolynomial τ ℂ_[p]) : Prop := ∀ n, MvPolynomial.coeff n a ∈ Formalism.L2.G.Pend.OcC p
variable (X : Sys p) (be : MvPowerSeries (Fin 2) (K0 p))
def PhB (j : ℕ) (v : X.Pl) : MvPowerSeries (X.EA j ⊕ X.EA j) (K0 p) :=
  ∑ e : Eidx (X.G.P.n' v) (NN X.G.P.m X.t j) (NN X.G.P.m X.t (j + 1)),
    sub2 p be (MvPowerSeries.X (Sum.inl (⟨v, e⟩ : X.EA j))) (MvPowerSeries.X (Sum.inr (⟨v, e⟩ : X.EA j)))
def FC (j : ℕ) (v : X.Pl) : MvPowerSeries (X.EA j ⊕ X.EA j) ℂ_[p] :=
  MvPowerSeries.map (algebraMap (K0 p) ℂ_[p]) (expS p (-PhB X be j v))
def ploc (j : ℕ) (I : X.ColCh j) (i0 : X.Pl → ℕ) (v : X.Pl) :
    MvPolynomial (Zidx (X.G.P.n' v) (NN X.G.P.m X.t j) (NN X.G.P.m X.t (j + 1))) (MvPolynomial (X.FrI j) ℂ_[p]) :=
  ∏ s : Fin (X.G.P.n' v), ∏ c ∈ range (X.nuv v (j + 1) s 1).toNat,
    (p : MvPolynomial (Zidx (X.G.P.n' v) (NN X.G.P.m X.t j) (NN X.G.P.m X.t (j + 1)))
      (MvPolynomial (X.FrI j) ℂ_[p])) ^ (X.colExp j I i0 v s c) *
    Matrix.det (Matrix.of fun (i i' : Fin (X.colHt v (j + 1) s c)) =>
      ∑ a : Fin (NN X.G.P.m X.t j),
        MvPolynomial.C (MvPolynomial.X (⟨v, (s, i.val, a)⟩ : X.FrI j)) *
          MvPolynomial.X ((s, a, I v s c i'.val) :
            Zidx (X.G.P.n' v) (NN X.G.P.m X.t j) (NN X.G.P.m X.t (j + 1))))
end Formalism.L2.KerInert.Ent
namespace Formalism.L2.KerInert
end Formalism.L2.KerInert


