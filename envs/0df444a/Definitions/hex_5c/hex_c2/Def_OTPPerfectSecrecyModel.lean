-- Prove2me | Definitions.hex_5c.hex_c2.Def_OTPPerfectSecrecyModel
-- name    : OTPPerfectSecrecyModel
-- status  : Definition
-- author  : @LG
-- created : 2026-12-04T19:40:57.544738+00:00
-- url     : https://prove2.me/theorems/5cc2f403-22d9-5d38-81e2-37f0ea3b3c51
-- title:
--   Boolean-vector one-time-pad probability model
-- statement:
--   Defines the uniform key PMF, the independent joint PMF of an arbitrary message source and a uniform key, the resulting ciphertext marginal PMF, and the ciphertext PMF induced by a uniform key for each fixed message.
-- source:
--   formalverification/lean4crypto, commit 46fc1fa8403c240958a5f7e607ee707aadc986fd, OTP/PerfectSecrecy.lean (definitions correspond to OTP/Basic.lean and OTP/Distributions.lean at the same commit)

import Definitions.hex_45.hex_2e.Def_OTPPerfectSecrecyBasic

namespace OTPPerfectSecrecy

noncomputable def μK {n : Nat} : PMF (Key n) :=
  PMF.uniformOfFintype (Key n)

noncomputable def μMK {n : Nat} (μM : PMF (Plaintext n)) : PMF (Plaintext n × Key n) :=
  PMF.bind μM (fun m => PMF.map (fun k => (m, k)) μK)

noncomputable def μC {n : Nat} (μM : PMF (Plaintext n)) : PMF (Ciphertext n) :=
  PMF.bind (μMK μM) (fun pair => PMF.pure (encrypt pair.1 pair.2))

noncomputable def μC_M {n : Nat} (m : Plaintext n) : PMF (Ciphertext n) :=
  PMF.map (fun k : Key n => encrypt m k) μK

end OTPPerfectSecrecy


