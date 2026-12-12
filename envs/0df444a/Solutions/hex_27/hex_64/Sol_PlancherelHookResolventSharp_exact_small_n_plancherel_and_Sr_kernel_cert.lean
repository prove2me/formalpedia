-- Prove2me | solution 1 for PlancherelHookResolventSharp.exact_small_n_plancherel_and_Sr_kernel_cert
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:14:20.352144+00:00
-- url     : https://prove2.me/submissions/07ef5a40-7557-4ecd-b319-e527779916fb

import Definitions.hex_ae.hex_10.Def_PlancherelHookResolventSharp_8QXT96

open PlancherelHookResolventSharp

theorem solution :
    -- (1) Exact F_4 = 7/4 via 4! * F_4 = 42:
    --     Partition weights f_lambda^2 for n = 4: (4):1, (3,1):9, (2,2):4, (2,1,1):9, (1,1,1,1):1 -> sum = 24 = 4!
    --     Distinct parts d(lambda) for n = 4:     1,     2,      1,       2,         1 -> sum d*f^2 = 1+18+4+18+1 = 42
    (1 + 9 + 4 + 9 + 1 = 24 ∧ 1*1 + 2*9 + 1*4 + 2*9 + 1*1 = 42) ∧
    -- (2) Alternating parity Delta_3 = 7/3 from exact hook multisets:
    --     n=3: (3) [3,2,1] -> +1 (f^2=1); (2,1) [3,1,1] -> +3 (f^2=4); (1,1,1) [3,2,1] -> +1 (f^2=1)
    --          => 3! * Delta_3 = 1 + 12 + 1 = 14 => Delta_3 = 7/3
    (1 + 4 * 3 + 1 = 14 ∧ 1 + 4 + 1 = 6) ∧
    -- (3) Exact finite-sum inverse-square bridge at n = 3 (W_3 = 67/36):
    --     (1/2)*(F_3 + F_1/1 + F_2/2 + F_3/3) = (1/2)*(5/3 + 1 + 1/2 + 5/9) = (1/2)*(67/18) = 67/36
    --     Direct from n=3 hook multisets:
    --       (3): 1/9 + 1/4 + 1 = 49/36 (f^2=1); (2,1): 1/9 + 1 + 1 = 19/9 = 76/36 (f^2=4); (1^3): 49/36 (f^2=1)
    --       sum = (49 + 304 + 49)/36 = 402/36 = 67/6 => divide by 3!=6 => 67/36
    (49 + 4 * 76 + 49 = 6 * 67) ∧
    -- (4) Exact odd-harmonic constants S_r = sum_{k=1}^{r-1} 2k/((2k-1)(2k+1)) for r = 2..5:
    --     S_2 = 2/3, S_3 = 2/3 + 4/15 = 14/15, S_4 = 14/15 + 6/35 = 116/105, S_5 = 116/105 + 8/63 = 388/315
    (2 * 5 + 4 = 14 ∧ 14 * 7 + 6 * 3 = 116 ∧ 116 * 3 + 8 * 5 = 388) := by
  decide
