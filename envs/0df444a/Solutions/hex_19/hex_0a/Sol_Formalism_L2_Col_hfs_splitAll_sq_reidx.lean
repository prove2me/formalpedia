-- Prove2me | solution 1 for Formalism.L2.Col.hfs_splitAll_sq_reidx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T07:12:56.501094+00:00
-- url     : https://prove2.me/submissions/3424fce7-9865-467c-8dc9-367111cabc2f

import Mathlib
import Definitions.hex_f3.hex_89.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSCoef
import Definitions.hex_98.hex_f3.Def_Formalism_LocalToGlobal_Columns_PathCountSymmetricHolds
import Definitions.hex_f1.hex_f0.Def_Formalism_LocalToGlobal_Divisibility_LiftLatInst
import Definitions.hex_9f.hex_0e.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HeckeFieldSplit
import Theorems.hex_42.hex_1a.Thm_Formalism_L2_Col_hfs_splitAll_formPts
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_4f.hex_f1.Thm_Formalism_L2_Col_LevFam_coefMap_inv
import Theorems.hex_8a.hex_56.Thm_Formalism_L2_Col_Lev_coefMap_inv
import Theorems.hex_69.hex_a0.Thm_Formalism_L2_Col_hfs_rhoV


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
variable {X : Fields} {L : Type} [Field L] [NumberField L] [StarRing L] (ι : X.K →+* L) {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))}
namespace Formalism.L2.Col
theorem _root_.solution {SG₁ SG₂ : Finset (HeightOneSpectrum (𝓞 X.E))} (h : SG₁ = SG₂) (lam : X.Tau → DomWeight n)
    (Λ : LevFam X.E X.K n SG₂) (S0 : Set (HeightOneSpectrum (𝓞 X.E)))
    (hfd : FiniteDimensional X.K (formGSD (squarePk X lam fun d : DecoSet X.E n ∅ SG₂ => d.1.N) Λ.inv).EqFun)
    (hc : HeckeCommAll (formPts (squarePk X lam fun d : DecoSet X.E n ∅ SG₂ => d.1.N) Λ.inv) S0) {p : X.K[X]}
    (hp : HeckePolyFor (heckeFamAll (formPts (squarePk X lam fun d : DecoSet X.E n ∅ SG₂ => d.1.N) Λ.inv) S0) p)
    (hsp : (p.map ι).Splits) :
    SplitOver (heckeFamAll (formPts (X := X.coefExt L ι) (squarePk (X.coefExt L ι) lam fun d : DecoSet X.E n ∅ SG₁ => d.1.N)
      ((Λ.coefMap ι).reidx h).inv) S0) := by
  subst h
  haveI := hfd
  have e : ((Λ.coefMap ι).reidx rfl).inv = Λ.inv.coefMap ι := LevFam.coefMap_inv (ι := ι) Λ
  rw [e]
  exact hfs_splitAll_formPts ι (squarePk X lam fun d : DecoSet X.E n ∅ SG₁ => d.1.N) Λ.inv S0 hc hp hsp
    (squarePk (X.coefExt L ι) lam fun d : DecoSet X.E n ∅ SG₁ => d.1.N).rho
    (squarePk (X.coefExt L ι) lam fun d : DecoSet X.E n ∅ SG₁ => d.1.N).pair
    (squarePk (X.coefExt L ι) lam fun d : DecoSet X.E n ∅ SG₁ => d.1.N).Nab
    (squarePk (X.coefExt L ι) lam fun d : DecoSet X.E n ∅ SG₁ => d.1.N).Del
    (fun γ v => hfs_rhoV (ι := ι) (lam := lam) (emb := X.emb) (γ := ufGL X.E n γ) (v := v))
end Formalism.L2.Col
