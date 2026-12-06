-- Prove2me | Definitions.hex_07.hex_cc.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_CocharacterLieDivisors_CocharacterLieAlgebra_StCochar
-- name    : Development_WeilBound_CoreStatements_PadicHodgeComparison_CocharacterLieDivisors_CocharacterLieAlgebra_StCochar
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T20:01:58.039115+00:00
-- url     : https://prove2.me/theorems/07ccd694-9522-52b4-8786-a10f861c6faa
-- title:
--   St Cochar
-- statement:
--   Definitions and structural lemmas for St Cochar, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/CocharacterLieDivisors/CocharacterLieAlgebra/StCochar.lean

import Definitions.hex_d6.hex_f6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_CocharacterLieDivisors_StGalW
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp Polynomial
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace PositivityTheory.AutomorphicGaloisHodgeTate.Div
def HTCochar : Prop :=
  ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
    (l : ℕ) [Fact l.Prime] (N n : ℕ) (V : G E Ω →* GL (Fin N) (Qbar l)), Continuous V → HTLac V n →
    ∃ (K' : Type) (_ : Field K') (_ : IsAlgClosed K') (_ : Algebra (Qbar l) K')
      (P : Matrix (Fin N) (Fin N) K') (k : Fin N → ℤ) (e : Fin n → ℤ),
      IsUnit P.det ∧ Function.Injective e ∧ IsLac (fun i => ((e i : ℤ) : ℚ)) ∧ (∀ i, ∃ j, k j = e i) ∧
      ∀ f : MvPolynomial (Fin N × Fin N) (Qbar l),
        (∀ g : G E Ω, MvPolynomial.eval (fun p : Fin N × Fin N => (V g : Matrix (Fin N) (Fin N) (Qbar l)) p.1 p.2) f = 0) →
        ∀ t : K', t ≠ 0 →
          MvPolynomial.eval (fun p : Fin N × Fin N => (P * Matrix.diagonal (fun j => t ^ (k j)) * P⁻¹) p.1 p.2)
            (MvPolynomial.map (algebraMap (Qbar l) K') f) = 0
def CocharToLie : Prop := HTCochar → SenWLac
end PositivityTheory.AutomorphicGaloisHodgeTate.Div


