-- Prove2me | solution 1 for Formalism.L2.Col.frameEntry_unscaled_eq_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T00:01:31.288325+00:00
-- url     : https://prove2.me/submissions/69cb796b-4b35-48b3-a74a-38fe5dfdf101

import Definitions.hex_20.hex_a7.Def_Formalism_LocalToGlobal_Columns_ChainTwCst
import Definitions.hex_03.hex_67.Def_Formalism_LocalToGlobal_Columns_ChainTwAn
import Theorems.hex_94.hex_26.Thm_Formalism_L2_Col_basisVec_eq_single
import Theorems.hex_af.hex_6f.Thm_Formalism_L2_Col_symFIdx_lt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)}
namespace Formalism.L2.Col
theorem _root_.solution (q : ℕ) {k₀ c' n' c n : ℕ} (hk' : k₀ ≤ n') (hk : k₀ ≤ n) (x : HomE E (n' + c') (n + c)) {p p' : ℕ}
    (hp : p < n + c) (hp' : p' < n' + c') :
    LocE.entB q k₀ c' n' c n 0 0 x p p' =
      x (Pi.single (⟨LocE.fIdx k₀ c' n' p', symFIdx_lt hk' hp'⟩ : Fin (n' + c')) 1) ⟨LocE.fIdx k₀ c n p, symFIdx_lt hk hp⟩ := by
  unfold LocE.entB
  rw [basisVec_eq_single (symFIdx_lt hk' hp')]
  unfold Loc.atN
  rw [dif_pos (symFIdx_lt hk hp)]
  have e0 : ∀ (N : ℕ) (p : ℕ), LocE.scE N (0 : ℕ → ℕ) p = 0 := fun N p => by
    unfold LocE.scE
    split_ifs <;> rfl
  rw [e0, e0, sub_self, zpow_zero, mul_one]
end Formalism.L2.Col
